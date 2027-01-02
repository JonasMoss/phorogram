module
public import GridCounts.StableAnchorDef
import Mathlib.Tactic

/-! # Measuring the tests for large slope changes

For oracle/notes/ratio-one-general.md §8, hypothesis (J).
At a fixed pair of neighbours the signed turn is measurable.
The requirement on all optimizers is the complement of a
zero-excess path test with a deterministic width constraint.
-/

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {S : Set ℝ} {l r p T σ γ c : ℝ} {W W' : ℝ → ℝ}

private def skipsAnchor (p T : ℝ) (x : ℕ → ℝ) (j : ℕ) :=
  ¬ ∃ i : ℕ, i+2 ≤ j ∧ x (i+1) = p ∧ (T/10 < x (i+1)-x i ∨ T/10 < x (i+2)-x (i+1))

private theorem anchorUsed_iff (hs : (S ∩ Icc l r).Finite) :
    anchorUsed S l r p T W ↔ ¬ ∃ x j, turnNear S l r 0 W x j ∧ skipsAnchor p T x j := by
  constructor
  · rintro h ⟨x,j,hx,hskip⟩
    apply hskip
    refine h hx.1 ⟨hx.1.mem,hx.1.inc,?_⟩
    intro y m h₀ h₁ hm hi
    have hy : Route S l r y m := ⟨h₀.trans hx.1.left,h₁.trans hx.1.right,hm,hi⟩
    simpa using hx.le hs hy
  · intro h x j hx hb
    apply Classical.byContradiction
    intro hskip
    refine h ⟨x,j,⟨hx,?_⟩,hskip⟩
    obtain ⟨y,m,hy,_,he⟩ := mem_routeCosts.mp
      (hx.minimum (P := fun _ _ => True) trivial hs (fee W id 0)).1
    rw [add_zero,← he]
    exact hb.best y m (hy.left.trans hx.left.symm) (hy.right.trans hx.right.symm) hy.mem hy.inc

theorem anchorUsed_congr (hs : (S ∩ Icc l r).Finite)
    (he : ∀ a ∈ S ∩ Icc l r, W' a = W a + c) :
    anchorUsed S l r p T W ↔ anchorUsed S l r p T W' := by
  rw [anchorUsed_iff hs,anchorUsed_iff hs]
  have he' : ∀ a ∈ S ∩ Icc l r, W a = W' a + (-c) := by
    intro a ha
    rw [he a ha]; ring
  refine not_congr (exists_congr fun x => exists_congr fun j => and_congr_left fun _ =>
    ⟨turnNear_shift he,turnNear_shift he'⟩)

/-- Test a disputed turn when both incident widths are at least the given floor. -/
def anchorWide (S : Set ℝ) (l r p T b σ γ : ℝ) (W : ℝ → ℝ) : Prop :=
  (∃ x j, turnNear S l r γ W x j ∧ ∃ i : ℕ, i+2 ≤ j ∧ x (i+1) = p ∧
    b ≤ x (i+1)-x i ∧ b ≤ x (i+2)-x (i+1) ∧
    T ≤ σ * edgeTurn W (x i) (x (i+1)) (x (i+2))) ∧
  (∃ y m, turnNear S l r γ W y m ∧ ¬ UsesSite y m p)

theorem anchorWide.dispute {b : ℝ} (h : anchorWide S l r p T b σ γ W) :
    anchorDispute S l r p T σ γ W := by
  obtain ⟨⟨x,j,hx,i,hi,hp,_,_,ht⟩,hskip⟩ := h
  exact ⟨⟨x,j,hx,i,hi,hp,ht⟩,hskip⟩

theorem anchorWide_iff {b : ℝ} (hsep : ∀ a ∈ S, ∀ v ∈ S, a < v → b ≤ v-a) :
    anchorWide S l r p T b σ γ W ↔ anchorDispute S l r p T σ γ W := by
  refine ⟨anchorWide.dispute,?_⟩
  rintro ⟨⟨x,j,hx,i,hi,hp,ht⟩,hskip⟩
  have hi' : i < j := by omega
  exact ⟨⟨x,j,hx,i,hi,hp,hsep _ (hx.1.mem _ hi'.le) _ (hx.1.mem _ hi') (hx.1.inc i hi'),
    hsep _ (hx.1.mem _ hi') _ (hx.1.mem _ hi) (hx.1.inc (i+1) hi),ht⟩,hskip⟩

private theorem anchorWide_zero :
    anchorWide S l r p T 0 σ γ W ↔ anchorDispute S l r p T σ γ W :=
  anchorWide_iff fun _ _ _ _ h => (sub_pos.mpr h).le

private theorem anchorWide_add {b : ℝ} (he : ∀ a ∈ S ∩ Icc l r, W' a = W a + c)
    (h : anchorWide S l r p T b σ γ W) : anchorWide S l r p T b σ γ W' := by
  obtain ⟨⟨x,j,hx,i,hi,hp,h₁,h₂,ht⟩,y,m,hy,hs⟩ := h
  refine ⟨⟨x,j,turnNear_shift he hx,i,hi,hp,h₁,h₂,?_⟩,y,m,turnNear_shift he hy,hs⟩
  simpa only [edgeTurn,edgeSlope,he _ (hx.1.site (show i ≤ j by omega)),
    he _ (hx.1.site (show i+1 ≤ j by omega)),he _ (hx.1.site hi),add_sub_add_right_eq_sub] using ht

theorem anchorWide_congr {b : ℝ} (he : ∀ a ∈ S ∩ Icc l r, W' a = W a + c) :
    anchorWide S l r p T b σ γ W ↔ anchorWide S l r p T b σ γ W' := by
  refine ⟨anchorWide_add he,anchorWide_add (c := -c) ?_⟩
  intro a ha
  rw [he a ha]; ring

theorem anchorDispute_congr (he : ∀ a ∈ S ∩ Icc l r, W' a = W a + c) :
    anchorDispute S l r p T σ γ W ↔ anchorDispute S l r p T σ γ W' := by
  rw [← anchorWide_zero,← anchorWide_zero]
  exact anchorWide_congr he

variable {Ω : Type*} [MeasurableSpace Ω]

theorem measurableSet_anchorUsed {W : Ω → ℝ → ℝ} (hs : (S ∩ Icc l r).Finite)
    (hw : ∀ a ∈ S ∩ Icc l r, Measurable (fun ω => W ω a)) (p T : ℝ) :
    MeasurableSet {ω | anchorUsed S l r p T (W ω)} := by
  simp_rw [anchorUsed_iff hs]
  exact (measurableSet_near_pred hs hw (skipsAnchor p T) 0).compl

theorem measurableSet_anchorWide {W : Ω → ℝ → ℝ} (hs : (S ∩ Icc l r).Finite)
    (hw : ∀ a ∈ S ∩ Icc l r, Measurable (fun ω => W ω a)) (p T w σ γ : ℝ) :
    MeasurableSet {ω | anchorWide S l r p T w σ γ (W ω)} := by
  let A := S ∩ Icc l r
  let P (a b v : A) (x : ℕ → ℝ) (j : ℕ) := ∃ i : ℕ, i+2 ≤ j ∧
    x (i+1) = p ∧ w ≤ x (i+1)-x i ∧ w ≤ x (i+2)-x (i+1) ∧
    x i = a.val ∧ x (i+1) = b.val ∧ x (i+2) = v.val
  have he (ω : Ω) : anchorWide S l r p T w σ γ (W ω) ↔
      (∃ a b v : A, (∃ x j, turnNear S l r γ (W ω) x j ∧ P a b v x j) ∧
        T ≤ σ * edgeTurn (W ω) a.val b.val v.val) ∧
      (∃ y m, turnNear S l r γ (W ω) y m ∧ ¬ UsesSite y m p) := by
    refine and_congr_left fun _ => ?_
    constructor
    · rintro ⟨x,j,hx,i,hi,hp,h₁,h₂,ht⟩
      exact ⟨⟨_,hx.1.site (show i ≤ j by omega)⟩,⟨_,hx.1.site (show i+1 ≤ j by omega)⟩,
        ⟨_,hx.1.site hi⟩,⟨x,j,hx,i,hi,hp,h₁,h₂,rfl,rfl,rfl⟩,ht⟩
    · rintro ⟨a,b,v,⟨x,j,hx,i,hi,hp,h₁,h₂,ha,hb,hv⟩,ht⟩
      exact ⟨x,j,hx,i,hi,hp,h₁,h₂,by rwa [ha,hb,hv]⟩
  have : Finite A := hs.to_subtype
  simp_rw [he]
  rw [ofPred_and]
  refine MeasurableSet.inter ?_ (measurableSet_near_pred hs hw (fun y m => ¬ UsesSite y m p) γ)
  rw [ofPred_exists]
  refine MeasurableSet.iUnion fun a => ?_
  rw [ofPred_exists]
  refine MeasurableSet.iUnion fun b => ?_
  rw [ofPred_exists]
  refine MeasurableSet.iUnion fun v => ?_
  have hm : Measurable (fun ω => σ * edgeTurn (W ω) a.val b.val v.val) := by
    have h₁ := hw _ a.property
    have h₂ := hw _ b.property
    have h₃ := hw _ v.property
    unfold edgeTurn edgeSlope
    fun_prop
  exact (measurableSet_near_pred hs hw (P a b v) γ).inter (measurableSet_le measurable_const hm)

theorem measurableSet_anchorDispute {W : Ω → ℝ → ℝ} (hs : (S ∩ Icc l r).Finite)
    (hw : ∀ a ∈ S ∩ Icc l r, Measurable (fun ω => W ω a)) (p T σ γ : ℝ) :
    MeasurableSet {ω | anchorDispute S l r p T σ γ (W ω)} := by
  simp_rw [← anchorWide_zero]
  exact measurableSet_anchorWide hs hw p T 0 σ γ

end OracleCount.GridCone
