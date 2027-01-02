module
public import GridCounts.StableThinBin
public import GridCounts.StableSurplus
import Mathlib.Tactic

/-! # Small turns in all partially refined bins

For oracle/notes/ratio-one-general.md §8, the zero-price stability
criterion. The coarse route may itself have excess cost. On each bin
with both ends retained, bound the absolute split surplus, then sum
the costs of the fine and coarse edges with bounded multiplicity.
-/

open Set
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

open scoped Classical

variable {S : Set ℝ} {W : ℝ → ℝ} {x y : ℕ → ℝ} {s d l r : ℝ} {j m t a b : ℕ}

private theorem thin_abs_segment (hfin : (S ∩ Icc l r).Finite) (hy : Route S l r y m)
    (hs : 0 < s) (hab : a ≤ b) (hb : b ≤ m) (hp : y a < y b) (I : Finset ℕ)
    (hI : ∀ i ∈ I, a ≤ i ∧ i+2 ≤ b ∧ s ≤ y (i+1)-y i ∧ s ≤ y (i+2)-y (i+1) ∧
      |edgeTurn W (y i) (y (i+1)) (y (i+2))|+d ≤ (y (i+2)-y i)/2) :
    ∑ _i ∈ I, s^2*d ≤ 2*((∑ i ∈ Finset.Ico a b,
      edgeExcess S l (fee W id 0) (y i) (y (i+1))) +
      7 * edgeExcess S l (fee W id 0) (y a) (y b)) := by
  let e (k : ℕ) := splitSurplus W (y a) (y b) (y k)
  let f (k : ℕ) := (y (k+1)-y k)*(|e k|+|e (k+1)|)
  have h₁ (i) (hi : i ∈ I) : s^2*d ≤ f i + f (i+1) := by
    obtain ⟨_,_,hl,hr,ht⟩ := hI i hi
    exact thin_surplus_abs (y a) (y b) hs hl hr ht
  have hsub (J : Finset ℕ) (hJ : J ⊆ Finset.Ico a b) :
      ∑ i ∈ J, f i ≤ ∑ i ∈ Finset.Ico a b, f i := by
    refine Finset.sum_le_sum_of_subset_of_nonneg hJ fun k hk _ => ?_
    exact mul_nonneg (sub_nonneg.mpr (hy.inc _ ((Finset.mem_Ico.mp hk).2.trans_le hb)).le)
      (add_nonneg (abs_nonneg _) (abs_nonneg _))
  have h₂ : I ⊆ Finset.Ico a b := by
    intro i hi
    obtain ⟨ha,hr,_⟩ := hI i hi
    exact Finset.mem_Ico.mpr ⟨ha,by omega⟩
  have h₃ : I.image Nat.succ ⊆ Finset.Ico a b := by
    intro k hk
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨ha,hr,_⟩ := hI i hi
    exact Finset.mem_Ico.mpr ⟨by omega,hr⟩
  have he := splitSurplus_abs_path (W := W) hfin hy hab hb rfl rfl hp
  have hcost : (∑ i ∈ Finset.Ico a b, edgeExcess S l (fee W id 0) (y i) (y (i+1))) =
      pathCost (fee W id 0) y a b - fee W id 0 (y a) (y b) +
        edgeExcess S l (fee W id 0) (y a) (y b) := by
    simp_rw [edgeExcess,show ∀ v w z : ℝ, v+w-z = w-(z-v) by intros; ring]
    rw [Finset.sum_sub_distrib,Finset.sum_Ico_sub (fun i => segmentValue S l (y i)
      (fee W id 0)) hab]
    unfold pathCost
    ring
  refine (Finset.sum_le_sum h₁).trans ?_
  rw [Finset.sum_add_distrib,← Finset.sum_image (f := f) Nat.succ_injective.injOn]
  refine (add_le_add (hsub _ h₂) (hsub _ h₃)).trans ?_
  rw [hcost,← two_mul]
  refine mul_le_mul_of_nonneg_left (he.trans_eq ?_) (by norm_num)
  ring

theorem thinKnots_partial (hfin : (S ∩ Icc l r).Finite) (hx : Route S l r x j)
    (hy : Route S l r y m) (hs : 0 < s) :
    s^2*d*(((thinKnots W s d x j y m).filter (inBin x j y m)).card:ℝ) ≤
      2*((pathCost (fee W id 0) y 0 m - segmentValue S l r (fee W id 0)) +
        7*(pathCost (fee W id 0) x 0 j - segmentValue S l r (fee W id 0))) := by
  let F := fee W id 0
  let I := fun t => refineInterval (x t) (x (t+1)) y m
  let E := edgeExcess S l F
  let Q := fun t => 2*((∑ i ∈ I t, E (y i) (y (i+1))) + 7*E (x t) (x (t+1)))
  have hi {t i} (h : i ∈ I t) : i < m := Finset.mem_range.mp (Finset.mem_filter.mp h).1
  have hQ (t) (ht : t < j) : 0 ≤ Q t := by
    have hl : l ∈ S := hx.left ▸ hx.mem 0 (Nat.zero_le _)
    have hx' := edgeExcess_nonneg hfin hl (hx.site ht.le) (hx.site ht) (hx.inc t ht) F
    have hy' : 0 ≤ ∑ i ∈ I t, E (y i) (y (i+1)) :=
      Finset.sum_nonneg fun i h => edgeExcess_nonneg hfin hl (hy.site (hi h).le)
        (hy.site (hi h)) (hy.inc i (hi h)) F
    exact mul_nonneg (by norm_num) (add_nonneg hy' (mul_nonneg (by norm_num) hx'))
  refine le_trans (thinKnots_sum hx hy (Finset.filter_subset _ _)
    (fun _ h => (Finset.mem_filter.mp h).2) hQ ?_) ?_
  · intro t ht a b hab hb h₁ h₂ J hJ
    have hp : y a < y b := by rw [h₁,h₂]; exact hx.inc t ht
    unfold Q I
    rw [← h₁,← h₂,hy.refineInterval_eq (hab.trans hb) hb]
    exact thin_abs_segment hfin hy hs hab hb hp J hJ
  · have hu (i) (h : i ∈ (Finset.range j).biUnion I) : i < m := by
      obtain ⟨_,_,hi'⟩ := Finset.mem_biUnion.mp h
      exact hi hi'
    unfold Q I E
    rw [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.mul_sum,hx.edgeExcess_sum,
      ← Finset.sum_biUnion (hx.refine_disjoint y m)]
    exact mul_le_mul_of_nonneg_left (add_le_add (hy.edgeExcess_bound hfin F hu) le_rfl)
      (by norm_num)

end OracleCount.GridCone
