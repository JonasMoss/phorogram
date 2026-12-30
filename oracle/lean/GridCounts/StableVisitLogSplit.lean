module
public import GridCounts.StableVisitBitEntropy
import Mathlib.Tactic

/-! # Splitting the logarithmic cost of selecting masks

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
At the first bit, pay for the loss of binary entropy. The remaining
cost is the mean cost of the two slices with their conditional weights.
An empty slice has zero weight.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


def visitLogCost (n : ℕ) (r : ℝ) := (n:ℝ)*log 2 - log r

theorem visit_log_split {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 < z)
    (he : x+y = z) (n : ℕ) :
    let p := x/z
    visitLogCost (n+1) z = visitBitLoss p +
      (p*visitLogCost n x + (1-p)*visitLogCost n y) := by
  intro p
  have hq : 1-p = y/z := by
    unfold p
    field_simp
    linarith
  have hh (v : ℝ) (hv : 0 ≤ v) :
      v/z * log (2*(v/z)) = v/z * (log 2 + log v - log z) := by
    rcases hv.eq_or_lt with rfl|h
    · simp
    rw [log_mul (by norm_num) (by positivity),log_div h.ne' hz.ne']
    ring
  unfold visitBitLoss visitLogCost
  rw [hq,show p = x/z from rfl,hh _ hx,hh _ hy,Nat.cast_add,Nat.cast_one]
  have hm : x/z + y/z = 1 := by rw [← add_div,he,div_self hz.ne']
  linear_combination -(log 2 + (n:ℝ)*log 2 - log z)*hm

end OracleCount.GridCone
