module
public import GridCounts.TieSplit
import Mathlib.Tactic

/-! # Reduced costs on a finite grid

For oracle/notes/ratio-one-general.md §8, the zero-price stability
criterion. The difference from optimal cost splits into nonnegative
edge costs. Swapping two edges or inserting a site is charged to
the old edges only.
-/

open Set
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

/-- Reduced edge cost for the potential given by optimal prefix costs. -/
def edgeExcess (S : Set ℝ) (l : ℝ) (F : ℝ → ℝ → ℝ) (a b : ℝ) : ℝ :=
  segmentValue S l a F + F a b - segmentValue S l b F

variable {S : Set ℝ} {l r a b c d : ℝ} {F : ℝ → ℝ → ℝ}
  {x : ℕ → ℝ} {j : ℕ}

private theorem Route.extend_cost (hx : Route S l a x j) (hb : b ∈ S) (hab : a < b) :
    pathCost F x 0 j + F a b ∈ routeCosts S l b (fun _ _ => True) F := by
  let y (i : ℕ) := if i ≤ j then x i else b
  have hy (i) (hi : i ≤ j) : y i = x i := by simp [y,hi]
  have hyj : y j = a := (hy j le_rfl).trans hx.right
  have hyb : y (j+1) = b := by simp [y]
  refine mem_routeCosts.mpr ⟨y,j+1,⟨(hy 0 (Nat.zero_le _)).trans hx.left,hyb,?_,?_⟩,trivial,?_⟩
  · intro i hi
    by_cases h : i ≤ j
    · rw [hy i h]
      exact hx.mem i h
    · rwa [show i = j+1 by omega,hyb]
  · intro i hi
    rcases (Nat.le_of_lt_succ hi).eq_or_lt with rfl|h
    · rwa [hyj,hyb]
    · rw [hy i h.le,hy _ h]
      exact hx.inc i h
  · have he : pathCost F y 0 j = pathCost F x 0 j := by
      simpa using pathCost_shift F (x := y) (y := x) (m := j) (a := 0) (b := 0)
        (fun i hi => by simpa using hy i hi)
    rw [← pathCost_add _ _ (Nat.zero_le j) (Nat.le_succ j),he,pathCost_single,hyj,hyb]

theorem edgeExcess_nonneg (hs : (S ∩ Icc l r).Finite) (hl : l ∈ S)
    (ha : a ∈ S ∩ Icc l r) (hb : b ∈ S ∩ Icc l r) (hab : a < b) (F : ℝ → ℝ → ℝ) :
    0 ≤ edgeExcess S l F a b := by
  have hmin {z : ℝ} (hz : z ∈ S ∩ Icc l r) :=
    segment_min (hs.subset (inter_subset_inter_right _ (Icc_subset_Icc le_rfl hz.2.2)))
      hl hz.1 hz.2.1 F
  obtain ⟨x,j,hx,_,he⟩ := mem_routeCosts.mp (hmin ha).1
  apply sub_nonneg.mpr
  rw [← he]
  exact (hmin hb).2 (hx.extend_cost hb.1 hab)

theorem Route.edgeExcess_sum (hx : Route S l r x j)
    (F : ℝ → ℝ → ℝ) :
    (∑ i ∈ Finset.range j, edgeExcess S l F (x i) (x (i+1))) =
      pathCost F x 0 j - segmentValue S l r F := by
  have hl : l ∈ S := hx.left ▸ hx.mem 0 (Nat.zero_le _)
  have hz : segmentValue S l l F = 0 := by
    obtain ⟨y,m,hy,_,he⟩ := mem_routeCosts.mp
      (segment_min (S := S) (by rw [Icc_self]; exact (finite_singleton l).inter_of_right _)
        hl hl le_rfl F).1
    have hm : m = 0 := by
      by_contra! hm
      have h := hy.mono (Nat.zero_le m) (le_refl m) (Nat.pos_of_ne_zero hm)
      rw [hy.left,hy.right] at h
      exact lt_irrefl _ h
    simpa [hm,pathCost] using he.symm
  simp_rw [edgeExcess,show ∀ v w z : ℝ, v+w-z = w-(z-v) by intros; ring]
  rw [Finset.sum_sub_distrib,Finset.sum_range_sub (fun i => segmentValue S l (x i) F),
    hx.right,hx.left,hz,sub_zero]
  simp [pathCost]

theorem Route.edgeExcess_bound (hx : Route S l r x j) (hs : (S ∩ Icc l r).Finite)
    (F : ℝ → ℝ → ℝ) {I : Finset ℕ} (hi : ∀ i ∈ I, i < j) :
    (∑ i ∈ I, edgeExcess S l F (x i) (x (i+1))) ≤
      pathCost F x 0 j - segmentValue S l r F := by
  rw [← hx.edgeExcess_sum]
  apply Finset.sum_le_sum_of_subset_of_nonneg (fun i h => Finset.mem_range.mpr (hi i h))
  intro i h _
  have hij := Finset.mem_range.mp h
  exact edgeExcess_nonneg hs (hx.left ▸ hx.mem 0 (Nat.zero_le _)) (hx.site hij.le)
    (hx.site hij) (hx.inc i hij) F

end OracleCount.GridCone
