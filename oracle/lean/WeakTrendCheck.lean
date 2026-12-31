import WeakTrend.Main
import Mathlib.Tactic

/-! Audit of the ratio five for weak trends, with an example. Run with
`lake env lean oracle/lean/WeakTrendCheck.lean`. The example is b_n = 1/(n+1), without a seed. -/

open MeasureTheory Filter OracleCount OracleCount.WeakTrend
open scoped ENNReal Topology
noncomputable section

#print axioms cubes_tendsto
#print axioms oracle_limit
#print axioms one_risk
#print axioms two_point
#print axioms ratio_lower
#print axioms ratio_upper
#print axioms ratio_five

/-- The slopes 1/(n+1). -/
def weakSlope (n : ℕ) : ℝ := 1/((n:ℝ)+1)

theorem weakSlope_ne (n : ℕ) : weakSlope n ≠ 0 := by unfold weakSlope; positivity

theorem weakSlope_zero : Tendsto (fun n : ℕ => √(n:ℝ) * weakSlope n) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => 1/√(n:ℝ)) atTop (𝓝 0) := by
    simp only [one_div]
    exact (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop
  refine squeeze_zero' (Eventually.of_forall fun n => by unfold weakSlope; positivity) ?_ h
  filter_upwards [eventually_gt_atTop 0] with n hn
  have h0 : 0 < √(n:ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  have h1 : √(n:ℝ)*√(n:ℝ) = n := Real.mul_self_sqrt (Nat.cast_nonneg n)
  rw [weakSlope, mul_one_div, div_le_div_iff₀ (by positivity) h0, h1]; linarith

/-- These are densities in H¹. -/
example (n : ℕ) : H1Density (wline (weakSlope n)) ∧ H1Density (wline (-weakSlope n)) := by
  have h : |weakSlope n| < 2 := by
    have h1 : weakSlope n ≤ 1 := by
      unfold weakSlope; exact (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have h2 : 0 ≤ weakSlope n := by unfold weakSlope; positivity
    rw [abs_of_nonneg h2]; linarith
  exact ⟨wline_h1 h, wline_h1 (by rwa [abs_neg])⟩

/-- The mean loss of the oracle is about 1/(60 n²). -/
example : Tendsto (fun n => oracleRisk (wline (weakSlope n)) n / weakSlope n ^ 2) atTop (𝓝 (1/60)) :=
  oracle_limit weakSlope_ne weakSlope_zero

/-- The ratio tends to five. -/
example : Tendsto (fun n => ⨅ q : {q : (Fin n → ℝ) → Unit → ℝ → ℝ // Est q},
    worstRatio (Measure.dirac ()) (weakSlope n) q.1) atTop (𝓝 5) :=
  ratio_five weakSlope_ne weakSlope_zero _
