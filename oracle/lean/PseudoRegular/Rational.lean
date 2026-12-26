module

public import PseudoRegular.Rounding
public import H1Counts.Counts
import Mathlib.Tactic

/-! Move a real partition to rational knots from the left. The finite-set argument
adapts Count.ApproxGrid and the continuous loss expansion follows H1Counts.Counts. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

variable {B : Bins} {n : ℕ} {f : ℝ → ℝ}

def edge (B : Bins) (i : ℕ) (e : ℝ × ℝ) := (shift B i e.1, shift B i e.2)

def rationalBins : Set Bins :=
  range fun p : Finset (ℚ × ℚ) => p.image fun e => ((e.1:ℝ),(e.2:ℝ))

theorem rationalBins_countable : rationalBins.Countable := countable_range _

theorem shifted_mem (B : Bins) (i : ℕ) : B.image (edge B i) ∈ rationalBins := by
  choose q hq using shift_rat B i
  refine ⟨B.image fun e => (q e.1,q e.2), ?_⟩
  simp only [Finset.image_image, hq, Function.comp_def]
  rfl

theorem shifted_free (h : FreePartition B) : ∀ᶠ i in atTop,
    FreePartition (B.image (edge B i)) ∧ InjOn (edge B i) (↑B : Set (ℝ × ℝ)) := by
  have hp : ∀ᶠ i in atTop, ∀ e ∈ B, shift B i e.1 < shift B i e.2 :=
    (Finset.eventually_all _).mpr fun e he =>
      (shift_spec h _).2.eventually_lt (shift_spec h _).2 (h.proper _ he).2.1
  let S : Finset ℝ := insert 0 (insert 1 (B.image Prod.fst ∪ B.image Prod.snd))
  have hm : ∀ᶠ i in atTop, ∀ x ∈ S, ∀ y ∈ S, x ≤ y → shift B i x ≤ shift B i y := by
    refine (Finset.eventually_all _).mpr fun x _ => (Finset.eventually_all _).mpr fun y _ => ?_
    by_cases a : x < y
    · filter_upwards [(shift_spec h _).2.eventually_lt (shift_spec h _).2 a] with i hi _ using hi.le
    · exact Eventually.of_forall fun i hi => le_of_eq (congrArg _ (hi.eq_of_not_lt a))
  filter_upwards [hm,hp] with i hm hp
  have l (e) (he : e ∈ B) : e.1 ∈ S := by simp [S,show ∃ a ∈ B, (a:ℝ × ℝ).1 = e.1 from ⟨e,he,rfl⟩]
  have r (e) (he : e ∈ B) : e.2 ∈ S := by simp [S,show ∃ a ∈ B, (a:ℝ × ℝ).2 = e.2 from ⟨e,he,rfl⟩]
  obtain ⟨h₀,h₁⟩ := shift_ends h i
  have hsep (e) (he : e ∈ B) (f) (hf : f ∈ B) :
      e = f ∨ shift B i e.2 ≤ shift B i f.1 ∨ shift B i f.2 ≤ shift B i e.1 :=
    (h.sep e he f hf).imp_right (Or.imp (hm _ (r e he) _ (l f hf)) (hm _ (r f hf) _ (l e he)))
  refine ⟨⟨?_,fun _ _ => ⟨trivial,trivial⟩,?_,?_⟩,?_⟩
  · intro a ha
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp ha
    exact ⟨h₀.ge.trans (hm 0 (by simp [S]) _ (l e he) (h.proper e he).1), hp e he,
      (hm _ (r e he) 1 (by simp [S]) (h.proper e he).2.2).trans_eq h₁⟩
  · intro a ha b hb
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp hb
    exact (hsep e he f hf).imp_left (congrArg (edge B i))
  · intro t ht
    let S := B.filter fun e => shift B i e.1 ≤ t
    obtain ⟨a,ha,hat⟩ := h.covers t ht
    have hS : S.Nonempty := ⟨a,Finset.mem_filter.mpr ⟨ha,
      ((shift_spec h a.1).1 i).trans hat.1⟩⟩
    obtain ⟨e,he,hmax⟩ := Finset.exists_max_image S (fun e => shift B i e.1) hS
    obtain ⟨heB,het⟩ := Finset.mem_filter.mp he
    refine ⟨_,Finset.mem_image_of_mem _ heB,het,?_⟩
    change t < shift B i e.2
    obtain ⟨hl,hlr,hr⟩ := h.proper e heB
    rcases hr.eq_or_lt with heq | hr'
    · rw [heq,h₁]
      exact ht.2
    by_contra! hle
    obtain ⟨f,hf,hft⟩ := h.covers e.2 ⟨hl.trans hlr.le,hr'⟩
    have hfm : f ∈ S := Finset.mem_filter.mpr ⟨hf,(hm _ (l f hf) _ (r e heB) hft.1).trans hle⟩
    have hef : e.2 ≤ f.1 := by
      rcases h.sep e heB f hf with rfl | h' | h'
      · exact (lt_irrefl _ hft.2).elim
      · exact h'
      · exact (hft.2.not_ge (h'.trans hlr.le)).elim
    exact (hp e heB).not_ge ((hm _ (r e heB) _ (l f hf) hef).trans (hmax f hfm))
  · intro e he f hf hef
    have heq : shift B i e.1 = shift B i f.1 := congrArg Prod.fst hef
    rcases hsep e he f hf with h' | h' | h'
    · exact h'
    · exact ((hp e he).not_ge (h'.trans_eq heq.symm)).elim
    · exact ((hp f hf).not_ge (h'.trans_eq heq)).elim

theorem cdf_shift (h : FreePartition B) (X : Fin n → ℝ) (x : ℝ) :
    ∀ᶠ i in atTop, leftCDF X (shift B i x) = leftCDF X x := by
  have he : ∀ᶠ i in atTop, ∀ j, X j < shift B i x ↔ X j < x := by
    refine eventually_all.mpr fun j => ?_
    by_cases hj : X j < x
    · filter_upwards [(shift_spec h x).2.eventually_const_lt hj] with i hi using iff_of_true hi hj
    · exact Eventually.of_forall fun i => iff_of_false (fun a => hj (a.trans_le ((shift_spec h x).1 i))) hj
  filter_upwards [he] with i hi
  simp_rw [leftCDF,hi]

theorem edge_tendsto (h : FreePartition B) (X : Fin n → ℝ) (hf : Continuous f) {x y : ℝ} (hxy : x < y) :
    Tendsto (fun G => binLossOf f X (shift B G x) (shift B G y)) atTop
      (𝓝 (binLossOf f X x y)) := by
  have hl := (shift_spec h x).2
  have hr := (shift_spec h y).2
  have hw := hr.sub hl
  have hF := prim_cont hf
  have hS : Continuous (prim fun x => f x ^ 2) := prim_cont (hf.pow 2)
  have form {l r : ℝ} (hlr : l < r) : binLossOf f X l r =
      (prim (fun x => f x ^ 2) r - prim (fun x => f x ^ 2) l) -
        2*(leftCDF X r - leftCDF X l)*((prim f r - prim f l)/(r-l)) +
        (leftCDF X r - leftCDF X l)^2/(r-l) := by
    have hw := (sub_pos.mpr hlr).ne'
    have h1 := loss_centered (X := X) hf hlr 0
    simp only [sub_zero, zero_mul] at h1
    rw [h1, prim_sub (f := fun x => f x ^ 2) (hf.pow 2), massErr, sampleMass_eq X hlr.le]
    field_simp; ring
  rw [form hxy]
  have hc := (((hS.continuousAt.tendsto.comp hr).sub (hS.continuousAt.tendsto.comp hl)).sub
    ((((hF.continuousAt.tendsto.comp hr).sub (hF.continuousAt.tendsto.comp hl)).div hw
      (sub_ne_zero.mpr hxy.ne')).const_mul (2*(leftCDF X y - leftCDF X x)))).add
    ((tendsto_const_nhds (x := (leftCDF X y - leftCDF X x)^2)).div hw (sub_ne_zero.mpr hxy.ne'))
  refine Tendsto.congr' ?_ hc
  filter_upwards [hl.eventually_lt hr hxy, cdf_shift h X x,
    cdf_shift h X y] with G h1 h2 h3
  rw [form h1, h2, h3]; rfl

theorem rational_approx (h : FreePartition B) (hf : Continuous f) (X : Fin n → ℝ) {v : ℝ}
    (hv : histLoss f X B < v) :
    ∃ P ∈ rationalBins, FreePartition P ∧ runs P ≤ runs B ∧ histLoss f X P < v := by
  rw [h.histLoss_cont X hf] at hv
  have hc : Tendsto (fun i => ∑ e ∈ B, binLossOf f X (shift B i e.1) (shift B i e.2))
      atTop (𝓝 (lossOf f X B)) :=
    tendsto_finsetSum _ fun e he => edge_tendsto h X hf (h.proper _ he).2.1
  obtain ⟨i, ⟨hi,hinj⟩, hi'⟩ := ((shifted_free h).and (hc.eventually_lt_const hv)).exists
  refine ⟨_,shifted_mem B i,hi,runs_warp_le h (down i),?_⟩
  rw [hi.histLoss_cont X hf, lossOf, Finset.sum_image hinj]
  exact hi'

end OracleCount.PseudoRegular
