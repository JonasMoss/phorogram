module
public import BestCount.Exists
import Mathlib.Tactic

/-! Examples and axioms for the loss at the best number of bins. -/
open MeasureTheory Set Filter Topology
open OracleCount OracleCount.BestCount OracleCount.Penalised.Local

/-- Ten units of length, least width 1/100: every number of bins from 1 to 1000 has a best fit. -/
example (W : Path) (m : ℕ) (h0 : 0 < m) (h1 : m ≤ 1000) : ∃ l, IsBest (1/100) 10 m W l :=
  exists_best (by norm_num) h0 (by have : (m:ℝ) ≤ 1000 := by exact_mod_cast h1
                                   linarith) W

/-- A width and a length exist at which the loss is within 1/100 of the constant, except with probability 1/100. -/
example : ∃ d L : ℝ, 0 < d ∧ d < 1/100 ∧ 100 < L ∧
    wiener {W | 1/100 ≤ |countRisk d L W/((2*Real.log (1/d))^(2/3:ℝ)*L)-6^(2/3:ℝ)/12|} ≤ ENNReal.ofReal (1/100) := by
  obtain ⟨d,h1,h2,h3⟩ := ((best_count (show (0:ℝ) < 1/100 by norm_num)).and
    (Filter.Eventually.and self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds (show (0:ℝ) < 1/100 by norm_num))))).exists
  obtain ⟨L,h4,h5⟩ := (h1.and (eventually_gt_atTop 100)).exists
  exact ⟨d,L,h2,h3,h5,h4⟩

#print axioms best_count
#print axioms exists_best
#print axioms fit_best
