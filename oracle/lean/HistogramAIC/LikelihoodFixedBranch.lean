module
public import HistogramAIC.LikelihoodFlow
public import HistogramAIC.LikelihoodProductDensity
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Tactic

/-! Spatial derivatives with the transport and the decoder indices held fixed.
See oracle/notes/likelihood-count.md, "Concentration on the price mesh in Lean". -/
open Metric Set Filter MeasureTheory
open scoped NNReal Topology
noncomputable section
@[expose] public section
namespace OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation.Transport

open PoissonGrid
variable {m n j : ℕ}

abbrev Selector (m n : ℕ) := Fin n → Option (Fin m)

def pick (a : Selector m n) (X : Sample m) : Sample n :=
  fun k => ((a k).map X).getD 2

theorem exists_pick (i : Fin (j+1)) (X : Sample m) :
    ∃ a : Selector m n, pick a X = decode n (record i (draw m X)) := by
  have h (k : Fin n) : ∃ r : Option (Fin m),
      (r.map X).getD 2 = decode n (record i (draw m X)) k := by
    by_cases hk : k.val < m
    · let u : Fin m := ⟨k.val,hk⟩
      change ∃ r : Option (Fin m), (r.map X).getD 2 = decode m (record i (draw m X)) u
      rw [decode_record]
      simp only [Function.comp_apply,pad]
      split
      · exact ⟨some _,rfl⟩
      · exact ⟨none,rfl⟩
    exact ⟨none,(padding i X k (le_of_not_gt hk)).symm⟩
  choose a ha using h
  exact ⟨a,funext ha⟩

variable (D : Transport n) (a : Selector m n)

def branch (t : ℝ) (X : Sample m) := D.motion (pick a X) t ∘ X

theorem pick_lip : LipschitzWith 1 (pick a) := by
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro X Y
  simp only [NNReal.coe_one,one_mul]
  apply (dist_pi_le_iff dist_nonneg).mpr
  intro k
  unfold pick
  cases a k with
  | none => simp
  | some r => exact dist_le_pi_dist X Y r

theorem coord_lip (t : ℝ) (k : Fin m) :
    LocallyLipschitz (fun X => D.branch a t X k) := by
  have h := (D.jointBound.locally t).comp
    ((pick_lip a).locallyLipschitz.prodMk (LipschitzWith.eval k).locallyLipschitz)
  have hs : LipschitzWith 1 (Prod.snd : Sample n × ℝ → ℝ) := by
    apply lipschitzWith_iff_dist_le_mul.mpr
    intro X Y
    simp [Prod.dist_eq]
  exact hs.locallyLipschitz.comp h

theorem branch_ae (t : ℝ) :
    ∀ᵐ X ∂iid m, DifferentiableAt ℝ (D.branch a t) X := by
  apply (iid_ac m).ae_le
  simp only [differentiableAt_pi]
  apply ae_all_iff.mpr
  intro k
  have h (r : ℕ) : ∀ᵐ X ∂(volume : Measure (Sample m)), ‖X‖ < r →
      DifferentiableAt ℝ (fun Y => D.branch a t Y k) X := by
    obtain ⟨K,hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
      (isCompact_closedBall (0 : Sample m) r) (D.coord_lip a t k).locallyLipschitzOn
    filter_upwards [hK.ae_differentiableWithinAt_of_mem (μ:=volume)] with X hx hr
    have hmem : closedBall (0 : Sample m) r ∈ 𝓝 X :=
      closedBall_mem_nhds_of_mem (by simpa using hr)
    exact (hx (mem_of_mem_nhds hmem)).differentiableAt hmem
  filter_upwards [ae_all_iff.mpr h] with X hx
  obtain ⟨r,hr⟩ := exists_nat_gt ‖X‖
  exact hx r hr

def speed (X : Sample m) : Sample m := fun k => D.velocity (pick a X,X k)

theorem pick_branch (hp : ∀ Y, D.velocity (Y,2) = 0) (X : Sample m) (s : ℝ) :
    pick a (D.branch a s X) = D.motion (pick a X) s ∘ pick a X := by
  funext k
  simp only [pick,Function.comp_apply]
  cases a k with
  | none => exact (D.fixed _ _ _ hp).symm
  | some r => rfl

theorem branch_add (hp : ∀ Y, D.velocity (Y,2) = 0) (X : Sample m) (s t : ℝ) :
    D.branch a t (D.branch a s X) = D.branch a (s+t) X := by
  change D.motion (pick a (D.branch a s X)) t ∘ D.branch a s X = _
  rw [D.pick_branch a hp]
  exact funext fun k => D.add _ _ _ _

theorem branch_deriv (hp : ∀ Y, D.velocity (Y,2) = 0) (X : Sample m) (t : ℝ) :
    HasDerivAt (fun s => D.branch a s X) (D.speed a (D.branch a t X)) t := by
  apply Iff.mpr hasDerivAt_pi
  intro k
  unfold speed
  rw [D.pick_branch a hp,D.sample_eq]
  exact D.deriv _ _ _

theorem spatial (hp : ∀ Y, D.velocity (Y,2) = 0) {g : Sample m → ℝ}
    (hg : Differentiable ℝ g) (t : ℝ) :
    ∀ᵐ X ∂iid m, fderiv ℝ (g ∘ D.branch a t) X (D.speed a X) =
      fderiv ℝ g (D.branch a t X) (D.speed a (D.branch a t X)) := by
  filter_upwards [D.branch_ae a t] with X hx
  have h0 : D.branch a 0 X = X := funext fun k => D.zero _ _
  have h := D.branch_deriv a hp X 0
  rw [h0] at h
  have h' := ((hg _).comp X hx).hasFDerivAt
  rw [← h0] at h'
  have u := h'.comp_hasDerivAt 0 h
  simp only [Function.comp_def, D.branch_add a hp,h0] at u
  have w : HasDerivAt (fun s => g (D.branch a (s+t) X))
      (fderiv ℝ g (D.branch a t X) (D.speed a (D.branch a t X))) 0 := by
    simpa only [Function.comp_def,zero_add] using
      ((hg _).hasFDerivAt.comp_hasDerivAt (0+t) (D.branch_deriv a hp X (0+t))).comp_add_const 0 t
  exact u.unique w

/-- A single null set suffices even when the choice is made from the data. -/
theorem ae_code {α : Type} [Countable α] (c : Sample n → α) (F : Sample n → Transport n)
    (hc : ∀ X Y, c X = c Y → F X = F Y) (P : Transport n → Selector m n → Sample m → Prop)
    (h : ∀ Y a, ∀ᵐ X ∂iid m, P (F Y) a X) :
    ∀ᵐ X ∂iid m, ∀ Y a, P (F Y) a X := by
  classical
  let Z := Function.invFun c
  have ha : ∀ᵐ X ∂iid m, ∀ z a, P (F (Z z)) a X :=
    ae_all_iff.mpr fun z => ae_all_iff.mpr (h (Z z))
  filter_upwards [ha] with X hx Y a
  rw [← hc (Z (c Y)) Y (Function.invFun_eq ⟨Y,rfl⟩)]
  exact hx _ _

end OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation.Transport
