module
public import HistogramAIC.LikelihoodSparse
import Mathlib.Tactic
/-! Rectangular change to spacing coordinates for the broad trace.
See oracle/notes/likelihood-count.md, "Concentration on the price mesh in Lean". -/
open Set Real Filter
open scoped Topology NNReal
noncomputable section
@[expose] public section

namespace OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation.Width.Short.ScorePair.MotionTest.Choices.Spacing

open Trace Sparse
variable {N m : ℕ} (e : Fin N → Fin m)

def shift (j : Fin N) : Sample m :=
  fun b => if ∃ k, e k = b ∧ j ≤ k then 1 else 0

theorem shift_at (he : Function.Injective e) (j k : Fin N) :
    shift e j (e k) = if j ≤ k then 1 else 0 := by
  simp [shift,he.eq_iff]

def synthesis : Matrix (Fin m) (Fin N) ℝ := Matrix.of fun b j => shift e j b

def extend (x : Sample m) : Sample (N+1) :=
  Fin.cons (α:=fun _ : Fin (N+1) => ℝ) 0 (x ∘ e)

def diff : Sample m →ₗ[ℝ] Sample N where
  toFun x i := extend e x i.succ - extend e x i.castSucc
  map_add' x y := by
    funext i
    have h (j : Fin (N+1)) : extend e (x+y) j = extend e x j + extend e y j := by
      cases j using Fin.cases <;> simp [extend]
    simp only [Pi.add_apply,h]
    ring
  map_smul' a x := by
    funext i
    have h (j : Fin (N+1)) : extend e (a • x) j = a * extend e x j := by
      cases j using Fin.cases <;> simp [extend]
    simp only [RingHom.id_apply,Pi.smul_apply,h,smul_eq_mul,mul_sub]

theorem reconstruct (he : Function.Injective e) (x : Sample m)
    (hx : ∀ b, b ∉ Set.range e → x b = 0) (b : Fin m) :
    ∑ j, shift e j b * diff e x j = x b := by
  by_cases hb : b ∈ Set.range e
  · obtain ⟨k,rfl⟩ := hb
    simp only [shift_at e he,ite_mul,one_mul,zero_mul]
    rw [← Finset.sum_filter,show Finset.univ.filter (fun j => j ≤ k) = Finset.Iic k by
      ext; simp]
    change (∑ j ∈ Finset.Iic k, (extend e x j.succ-extend e x j.castSucc)) = _
    rw [Fin.sum_Iic_sub]
    simp [extend]
  rw [hx b hb]
  apply Finset.sum_eq_zero
  intro j _
  have hf : ¬ ∃ k, e k = b ∧ j ≤ k := fun ⟨k,hk,_⟩ => hb ⟨k,hk⟩
  simp [shift,hf]

variable {v : Sample m → Sample m} {X : Sample m}

def rows (v : Sample m → Sample m) (X : Sample m) :=
  LinearMap.toMatrix' ((diff e).comp (fderiv ℝ v X).toLinearMap)

theorem factor (he : Function.Injective e) (hr : Rows v X)
    (hs : ∀ b, b ∉ Set.range e → v X b = 0) :
    jacobian v X = synthesis e * rows e v X := by
  ext b c
  simp only [jacobian,rows,Matrix.mul_apply,LinearMap.toMatrix'_apply,LinearMap.comp_apply]
  exact (reconstruct e he _ (fun j hj => hr j (hs j hj) _) b).symm

def entry (v : Sample m → Sample m) (X : Sample m) (i j : Fin N) :=
  diff e (fderiv ℝ v X (shift e j)) i

theorem square_trace (he : Function.Injective e) (hr : Rows v X)
    (hs : ∀ b, b ∉ Set.range e → v X b = 0) :
    (jacobian v X * jacobian v X).trace =
      ∑ i, ∑ j, entry e v X i j * entry e v X j i := by
  have H (i j : Fin N) : (rows e v X * synthesis e) i j = entry e v X i j := by
    change ((rows e v X).mulVec (shift e j)) i = _
    rw [rows,LinearMap.toMatrix'_mulVec]
    rfl
  rw [factor e he hr hs,← sq,Matrix.trace_mul_pow_comm_of_ne_zero _ _ (by decide : 2 ≠ 0),sq]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.diag_apply,Matrix.mul_apply]
  simp only [H]


open Broad
variable {b c : ℕ}

def group (N b c : ℕ) (i : Fin N) : Fin (splits N b c+1) :=
  ⟨min (i.val/b) (splits N b c),Nat.lt_succ_of_le (min_le_right ..)⟩

theorem group_card (hb : 0 < b) (hc : N ≤ c) (hn : b ≤ N+1) (i : Fin N) :
    (Finset.univ.filter fun j => group N b c j = group N b c i).card ≤ 2*b := by
  let a := group N b c i
  have hu := (group_size (n:=N) le_rfl hb hc hn a).2
  change ((slots N b c a).image (Broad.edge N N)).card ≤ _ at hu
  rw [Finset.card_image_of_injOn ((edge_inj le_rfl).mono
    (show ↑(slots N b c a) ⊆ ↑(Finset.range (N+1)) from fun _ h => (Finset.mem_filter.mp h).1))] at hu
  apply le_trans _ hu
  apply Finset.card_le_card_of_injOn Fin.val _ (Fin.val_injective.injOn)
  intro j hj
  have hj' := (Finset.mem_filter.mp hj).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),congrArg Fin.val hj'⟩

theorem triangular {D B : ℝ} (he : Function.Injective e) (hr : Rows v X)
    (hs : ∀ j, j ∉ Set.range e → v X j = 0)
    (hb : 0 < b) (hc : N ≤ c) (hn : b ≤ N+1)
    (hzero : ∀ i j, group N b c i < group N b c j → entry e v X i j = 0)
    (hd : ∀ i, |entry e v X i i| ≤ D)
    (hu : ∀ i j, group N b c i = group N b c j → i ≠ j → |entry e v X i j| ≤ B) :
    (jacobian v X * jacobian v X).trace ≤ N * (D^2 + 2*b*B^2) := by
  rw [square_trace e he hr hs]
  apply le_trans (b:=∑ _i : Fin N, (D^2 + 2*b*B^2)) _ (by simp [mul_add])
  apply Finset.sum_le_sum
  intro i _
  let G := group N b c
  refine le_trans (b:=∑ j, ((if i = j then D^2 else 0) +
    (if G j = G i then B^2 else 0))) (Finset.sum_le_sum ?_) ?_
  · intro j _
    by_cases hij : i = j
    · subst j
      simp only [↓reduceIte,← sq]
      exact (show entry e v X i i ^ 2 ≤ D^2 by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hd i) _).trans
          (le_add_of_nonneg_right (sq_nonneg _))
    rw [ite_eq_right hij,zero_add]
    rcases lt_trichotomy (G i) (G j) with h|h|h
    · rw [hzero i j h,zero_mul,ite_eq_right h.ne']
    · rw [ite_eq_left h.symm,sq]
      apply (le_abs_self _).trans
      rw [abs_mul]
      exact mul_le_mul (hu i j h hij) (hu j i h.symm (Ne.symm hij))
        (abs_nonneg _) ((abs_nonneg _).trans (hu i j h hij))
    rw [hzero j i h,mul_zero,ite_eq_right h.ne]
  rw [Finset.sum_add_distrib,← Finset.sum_filter,← Finset.sum_filter,Finset.sum_const,
    Finset.sum_const,nsmul_eq_mul,nsmul_eq_mul]
  have hg : ((Finset.univ.filter fun j => G j = G i).card:ℝ) ≤ 2*b := by
    exact_mod_cast group_card hb hc hn i
  rw [show (Finset.univ.filter fun a => i = a) = {i} by ext; simp [eq_comm]]
  simpa using add_le_add (le_refl (D^2)) (mul_le_mul_of_nonneg_right hg (sq_nonneg B))


theorem entry_bound (i j : Fin N) {K : ℝ} (hk : 0 ≤ K)
    (h : ∀ᶠ t : ℝ in 𝓝 0, |diff e (v (X+t • shift e j)) i-diff e (v X) i| ≤ K*|t|) :
    |entry e v X i j| ≤ K := by
  by_cases hv : DifferentiableAt ℝ v X
  · let f := fun t : ℝ => X+t • shift e j
    have ha : HasDerivAt f (shift e j) 0 := by
      simpa [f] using ((hasDerivAt_id' (0:ℝ)).smul_const (shift e j)).const_add X
    have hb := (show DifferentiableAt ℝ v (f 0) by simpa [f] using hv).hasFDerivAt.comp_hasDerivAt 0 ha
    let D := (diff e).toContinuousLinearMap
    have hd := (D.hasFDerivAt (x:=v (f 0))).comp_hasDerivAt 0 hb
    have hi := ((ContinuousLinearMap.proj i : Sample N →L[ℝ] ℝ).hasFDerivAt
      (x:=D (v (f 0)))).comp_hasDerivAt 0 hd
    have ht : HasDerivAt (fun t : ℝ => diff e (v (X+t • shift e j)) i) (entry e v X i j) 0 := by
      simpa [D,f,Function.comp_def,entry] using hi
    rw [← Real.norm_eq_abs]
    apply ht.le_of_lip' hk
    simpa [Real.norm_eq_abs] using h
  simp [entry,fderiv_zero_of_not_differentiableAt hv,hk]

theorem energy_bound {D B V : ℝ} (he : Function.Injective e) (hr : Rows v X)
    (hs : ∀ j, j ∉ Set.range e → v X j = 0)
    (hb : 0 < b) (hc : N ≤ c) (hn : b ≤ N+1)
    (hzero : ∀ i j, group N b c i < group N b c j → entry e v X i j = 0)
    (hd : ∀ i, |entry e v X i i| ≤ D)
    (hu : ∀ i j, group N b c i = group N b c j → i ≠ j → |entry e v X i j| ≤ B)
    (hv : ∀ j, |v X j| ≤ V) (hx : ∀ j, 0 ≤ X j) :
    energy v X ≤ N * (D^2 + 2*b*B^2 + (2*V)^2) := by
  rw [energy,mul_add]
  apply add_le_add (triangular e he hr hs hb hc hn hzero hd hu)
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image e)) (by
    intro j _ hj
    have h : j ∉ Set.range e := by simpa using hj
    simp [drift,hs j h]),Finset.sum_image he.injOn]
  refine le_trans (b:=∑ _j : Fin N, (2*V)^2) (Finset.sum_le_sum ?_) (by simp)
  intro j _
  rw [← sq_abs]
  apply pow_le_pow_left₀ (abs_nonneg _)
  have hp : 0 < density (X (e j)) := by unfold density; linarith [hx (e j)]
  rw [drift,abs_div,abs_of_pos hp,div_le_iff₀ hp]
  unfold density
  nlinarith [hv (e j),hx (e j),abs_nonneg (v X (e j))]

end OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation.Width.Short.ScorePair.MotionTest.Choices.Spacing
