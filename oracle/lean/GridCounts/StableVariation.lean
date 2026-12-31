module
public import GridCounts.StableDetourDef
public import GridCounts.StableMark
import Mathlib.Tactic

/-! # Total variation of slope at missed knots

For oracle/notes/ratio-one-general.md §8, the zero-price stability
criterion. A zero-price optimum permits deletion of each knot.
This bounds each slope change by the average of its two incident
widths. Truncate both widths when all missed turns are small.
-/

noncomputable section
@[expose] public section
namespace OracleCount.GridCone

open Finset
open scoped Classical

def missedTurn (W : ℝ → ℝ) (x : ℕ → ℝ) (j : ℕ) (y : ℕ → ℝ) (m : ℕ) :=
  ∑ i ∈ missedKnots x j y m, |edgeTurn W (x i) (x (i+1)) (x (i+2))|

variable {S : Set ℝ} {W : ℝ → ℝ} {x y : ℕ → ℝ} {j m i : ℕ} {T : ℝ}

private theorem turn_le_avg {A B v : ℝ} (hA : 0 < A) (hB : 0 < B)
    (h : 0 ≤ splitGain A B v) : v ≤ (A+B)/2 := by
  have he : (1/A+1/B)*splitGain A B v = (A+B)^2/4-v^2 := by
    unfold splitGain
    field_simp
    ring
  apply le_of_sq_le_sq _ (by positivity)
  linarith only [he,mul_nonneg (by positivity : 0 ≤ 1/A+1/B) h]

theorem BestPath.turn_le_avg (hx : BestPath S (fee W id 0) x j) (hi : i+2 ≤ j) :
    |edgeTurn W (x i) (x (i+1)) (x (i+2))| ≤
      ((x (i+1)-x i)+(x (i+2)-x (i+1)))/2 := by
  have hz : linePrice 1 0 = 0 := by simp [linePrice]
  rw [← hz] at hx
  have hg := hx.mark_split hi
  rw [hz] at hg
  exact GridCone.turn_le_avg (sub_pos.mpr (hx.inc _ (by omega)))
    (sub_pos.mpr (hx.inc _ hi)) hg

private theorem turn_min {A B v : ℝ} (hA : 0 < A) (hB : 0 < B) (hT : 0 < T)
    (h : v ≤ (A+B)/2) (hv : v ≤ T) : v ≤ min T A + min T B := by
  rcases le_total T A with h₁|h₁
  · rw [min_eq_left h₁]
    exact hv.trans (le_add_of_nonneg_right (le_min hT.le hB.le))
  rw [min_eq_right h₁]
  rcases le_total T B with h₂|h₂
  · rw [min_eq_left h₂]
    exact hv.trans (le_add_of_nonneg_left hA.le)
  rw [min_eq_right h₂]
  linarith only [h,hA,hB]

theorem BestPath.missedTurn_le (hx : BestPath S (fee W id 0) x j) (hT : 0 < T)
    (h : ∀ i ∈ missedKnots x j y m, |edgeTurn W (x i) (x (i+1)) (x (i+2))| ≤ T) :
    missedTurn W x j y m ≤ 2 * ∑ i ∈ range j, min T (x (i+1)-x i) := by
  let I := missedKnots x j y m
  let f (i : ℕ) := min T (x (i+1)-x i)
  have hi (i) (hi : i ∈ I) : i+2 ≤ j := (mem_filter.mp hi).2.1
  have hb (i) (hi' : i ∈ I) : |edgeTurn W (x i) (x (i+1)) (x (i+2))| ≤ f i + f (i+1) :=
    turn_min (sub_pos.mpr (hx.inc i (mem_range.mp (mem_filter.mp hi').1)))
      (sub_pos.mpr (hx.inc (i+1) (hi i hi'))) hT (hx.turn_le_avg (hi i hi')) (h i hi')
  have hsub (J : Finset ℕ) (hJ : J ⊆ range j) :
      ∑ i ∈ J, f i ≤ ∑ i ∈ range j, f i :=
    sum_le_sum_of_subset_of_nonneg hJ fun i h' _ =>
      le_min hT.le (sub_nonneg.mpr (hx.inc i (mem_range.mp h')).le)
  refine (sum_le_sum hb).trans ?_
  rw [sum_add_distrib,two_mul]
  refine add_le_add (hsub I (filter_subset _ _)) ?_
  change (∑ i ∈ I, f (Nat.succ i)) ≤ ∑ i ∈ range j, f i
  rw [← sum_image (f := f) Nat.succ_injective.injOn]
  apply hsub
  intro k hk
  obtain ⟨i,h',rfl⟩ := mem_image.mp hk
  exact mem_range.mpr (hi i h')

end OracleCount.GridCone
