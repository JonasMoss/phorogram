module
public import GridCounts.StableMatch
public import GridCounts.StableChordEnergy
import Mathlib.Tactic

/-! # A lower bound for the slope error of a coarser path

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Match knots by the midpoints of the first path's edges.
A knot without a match has one rival slope across both half-edges.
Only one of the two edges needs to contribute, and on each
edge we can cap the charge at a single knot's cost.
-/

open Real Set MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


open Finset

/-- Integral of the squared slope difference over one bin of the first path. -/
def slopeRow (W : ℝ → ℝ) (x : ℕ → ℝ) (i : ℕ) (y : ℕ → ℝ) (m : ℕ) :=
  ∑ n ∈ range m, max 0 (min (x (i+1)) (y (n+1)) - max (x i) (y n)) *
    (edgeSlope W (x i) (x (i+1)) - edgeSlope W (y n) (y (n+1)))^2

/-- Count the squared slope error only up to a fixed amount per bin. -/
def cappedEnergy (W : ℝ → ℝ) (b : ℝ) (x : ℕ → ℝ) (j : ℕ) (y : ℕ → ℝ) (m : ℕ) :=
  ∑ i ∈ range j, min b (slopeRow W x i y m)

variable {W : ℝ → ℝ} {x y : ℕ → ℝ} {j m i n : ℕ} {S : Set ℝ} {l r a B b : ℝ}

theorem slopeRow_nonneg : 0 ≤ slopeRow W x i y m :=
  sum_nonneg fun _ _ => mul_nonneg (le_max_left _ _) (sq_nonneg _)

theorem slopeRow_overlap (hn : n < m)
    (hb : b ≤ min (x (i+1)) (y (n+1)) - max (x i) (y n)) :
    b*(edgeSlope W (x i) (x (i+1)) - edgeSlope W (y n) (y (n+1)))^2 ≤
      slopeRow W x i y m :=
  (mul_le_mul_of_nonneg_right (hb.trans (le_max_right _ _)) (sq_nonneg _)).trans
    (single_le_sum (f := fun n => max 0 (min (x (i+1)) (y (n+1)) - max (x i) (y n)) *
      (edgeSlope W (x i) (x (i+1)) - edgeSlope W (y n) (y (n+1)))^2)
      (fun _ _ => mul_nonneg (le_max_left _ _) (sq_nonneg _)) (mem_range.mpr hn))

theorem Route.unmatched_energy (hx : Route S l r x j) (hy : Route S l r y m)
    (hi : i ∈ unmatched x j y m) (ha : 0 < a) (hB : 0 < B) (hb : 0 ≤ b)
    (hgood : i ∉ badTriple W B a x j) :
    min b (a^2/(2*B)) ≤ min b (slopeRow W x i y m) + min b (slopeRow W x (i+1) y m) := by
  have hi' := (mem_filter.mp hi).1
  have hi₀ := mem_range.mp hi'
  have hl := hx.inc i (by omega)
  have hr := hx.inc (i+1) (by omega)
  obtain ⟨hw,hc⟩ := not_not.mp (fun h => hgood (mem_filter.mpr ⟨hi',h⟩))
  obtain ⟨n,hn,h₁,h₂⟩ := hx.unmatched_cover hy hi
  have h₃ : (x (i+1)-x i)/2 ≤ min (x (i+1)) (y (n+1)) - max (x i) (y n) := by
    rw [min_eq_left (by linarith : x (i+1) ≤ y (n+1)),le_sub_comm]
    exact max_le (by linarith) (by linarith)
  have h₄ : (x (i+2)-x (i+1))/2 ≤ min (x (i+2)) (y (n+1)) - max (x (i+1)) (y n) := by
    rw [max_eq_left (by linarith : y n ≤ x (i+1)),le_sub_iff_add_le]
    exact le_min (by linarith) (by linarith)
  have h := (chord_energy hl hr ha hB hw hc (edgeSlope W (y n) (y (n+1)))).trans
    (add_le_add (slopeRow_overlap (W:=W) hn h₃) (slopeRow_overlap (W:=W) (i:=i+1) hn h₄))
  have hb' := min_le_left b (a^2/(2*B))
  rcases le_total b (slopeRow W x i y m) with h₅|h₅
  · rw [min_eq_left h₅]
    exact hb'.trans (le_add_of_nonneg_right (le_min hb slopeRow_nonneg))
  rw [min_eq_right h₅]
  rcases le_total b (slopeRow W x (i+1) y m) with h₆|h₆
  · rw [min_eq_left h₆]
    exact hb'.trans (le_add_of_nonneg_left slopeRow_nonneg)
  rw [min_eq_right h₆]
  exact (min_le_right _ _).trans h

end OracleCount.GridCone
