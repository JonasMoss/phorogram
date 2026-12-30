module
public import GridCounts.StableVisitChordSection
public import GridCounts.GaussPrice
import Mathlib.Tactic

/-! # Comparing with full-lattice competitors

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
A route beating the direct edge stays inside the strip under the
price budget. At zero price this holds without any count cap.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {S : Set ℝ} {W V : ℝ → ℝ} {D u v l L e f : ℝ}
    {x y : ℕ → ℝ} {a b j m : ℕ}

private theorem visit_competitor_mem (hy : Route S l L y m)
    (hl : l < L) (hd : L-l ≤ D) (hv : m*|v| ≤ D^3)
    (hc : pathCost (fee W id v) y 0 m ≤ fee W id v l L) :
    ∀ i ≤ m, y i ∈ visitChordSites S W D l L := by
  have hm : 0 < m := by
    by_contra! h
    have := hy.right
    rw [Nat.eq_zero_of_le_zero h,hy.left] at this
    exact hl.ne this
  intro i hi
  have hs := hy.site hi
  refine ⟨hs.1,hs.2.1,hs.2.2,?_⟩
  rw [← hy.left,← hy.right] at hd hc ⊢
  exact hy.tube_knot_sharp hm le_rfl (Nat.zero_le i) hi hd (by simpa using hv) hc

/-- The strip can be dropped for a nonnegative price. For subsidies
it suffices to bound the competitor's total subsidy, or to compare
its unpriced cost with the direct edge. -/
theorem BestPath.visit_chord_compare
    (ox : BestPath (visitChordSites S W D (x 0) (x j)) (fee W id v) x j)
    (hj : 0 < j) (hd : x j - x 0 ≤ D) (hy : Route S (x 0) (x j) y m)
    (h : 0 ≤ v ∨ m*|v| ≤ D^3 ∨
      pathCost (fee W id 0) y 0 m ≤ fee W id 0 (x 0) (x j)) :
    pathCost (fee W id v) x 0 j ≤ pathCost (fee W id v) y 0 m := by
  have hl := ox.mono hj le_rfl
  have hD := (sub_pos.mpr hl).trans_le hd
  have hb := ox.visit_direct hj le_rfl
  by_cases he : pathCost (fee W id 0) y 0 m ≤ fee W id 0 (x 0) (x j)
  · exact ox.best _ _ hy.left hy.right
      (visit_competitor_mem hy hl hd (by simp; positivity) he) hy.inc
  rcases h with hv|hv|hv
  · have hm : 1 ≤ (m:ℝ) := by
      apply Nat.one_le_cast.mpr
      by_contra! hm
      have := hy.right
      rw [show m = 0 by omega,hy.left] at this
      exact hl.ne this
    refine hb.trans ?_
    rw [fee_path_price]
    simp only [fee,add_zero] at he ⊢
    exact add_le_add (le_of_not_ge he) (le_mul_of_one_le_left hv hm)
  · rcases le_total (fee W id v (x 0) (x j)) (pathCost (fee W id v) y 0 m) with hs|hs
    · exact hb.trans hs
    exact ox.best _ _ hy.left hy.right (visit_competitor_mem hy hl hd hv hs) hy.inc
  exact (he hv).elim

theorem BestPath.visit_chord_positive
    (ox : BestPath (visitChordSites S W D (x 0) (x j)) (fee W id v) x j)
    (hj : 0 < j) (hd : x j - x 0 ≤ D) (hv : 0 ≤ v) :
    BestPath S (fee W id v) x j := by
  refine ⟨fun i hi => (ox.mem i hi).1,ox.inc,?_⟩
  intro y m hl hr hm hi
  exact ox.visit_chord_compare hj hd ⟨hl,hr,hm,hi⟩ (.inl hv)

/-- At either sign, the price orders the strip optimum against
every zero-price optimum on the full lattice. -/
theorem BestPath.visit_chord_order
    (ox : BestPath (visitChordSites S W D (x 0) (x j)) (fee W id v) x j)
    (hj : 0 < j) (hd : x j - x 0 ≤ D) (oy : BestPath S (fee W id 0) y m)
    (hl : y 0 = x 0) (hr : y m = x j) :
    0 ≤ pathCost (fee W id 0) x 0 j - pathCost (fee W id 0) y 0 m ∧
      pathCost (fee W id 0) x 0 j - pathCost (fee W id 0) y 0 m ≤ ((m:ℝ)-j)*v := by
  have hm : 0 < m := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,hl] at hr
    exact (ox.mono hj le_rfl).ne hr
  refine ⟨sub_nonneg.mpr (oy.best _ _ hl.symm hr.symm (fun i hi => (ox.mem i hi).1) ox.inc),?_⟩
  have he := oy.visit_direct hm le_rfl
  rw [hl,hr] at he
  have h := ox.visit_chord_compare hj hd (oy.route hl hr) (.inr (.inr he))
  rw [fee_path_price W id v x,fee_path_price W id v y] at h
  linarith only [h]

end OracleCount.GridCone
