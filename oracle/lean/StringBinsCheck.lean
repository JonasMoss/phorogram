import StringBins.FewBins
import StringBins.LocalCount

/-! Audit of the bounds for a partition with as many bins as the taut string, with an example. Run
with `lake env lean oracle/lean/StringBinsCheck.lean`. -/

open MeasureTheory Set Filter Real
open OracleCount OracleCount.GeneralPilot OracleCount.SharpRisk OracleCount.TautString
open OracleCount.Budget OracleCount.EdgePlaces OracleCount.StringBins OracleCount.Information
open scoped Topology

#print axioms price_le
#print axioms curve_le
#print axioms theta_integrable
#print axioms best_partition
#print axioms vertex_rate
#print axioms local_count

theorem density_monotone : PiecewiseMonotone density := by
  refine ⟨1, fun i => (i:ℝ), Nat.mono_cast, by simp, by simp, fun i _ => .inl ?_⟩
  intro x _ y _ h
  unfold density; linarith

theorem density_theta : 1.327 * ∫ x in (0:ℝ)..1, theta density x ≤ 1.36 := by
  have e : ∫ x in (0:ℝ)..1, theta density x = ∫ x in (0:ℝ)..1, (x + 1/2)^(-(1/3):ℝ) := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le zero_le_one] at hx
    have hd : deriv density x = 1 := by
      have : HasDerivAt density 1 x := by
        unfold density; exact (hasDerivAt_id x).const_add (1/2)
      exact this.deriv
    have hx0 : 0 ≤ x + 1/2 := by linarith [hx.1]
    simp only [theta, hd]
    rw [Real.rpow_neg hx0, ← Real.inv_rpow hx0]
    congr 1; unfold density; norm_num [add_comm]
  rw [e, intervalIntegral.integral_comp_add_right (fun x => x^(-(1/3):ℝ)),
    integral_rpow (.inl (by norm_num))]
  have h1 : (1+1/2:ℝ)^(-(1/3)+1:ℝ) ≤ 1.3104 := by
    refine le_of_pow_le_pow_left₀ three_ne_zero (by norm_num) ?_
    rw [← Real.rpow_mul_natCast (by norm_num)]; norm_num
  have h2 : 0.6299 ≤ (0+1/2:ℝ)^(-(1/3)+1:ℝ) := by
    refine le_of_pow_le_pow_left₀ three_ne_zero (by positivity) ?_
    rw [← Real.rpow_mul_natCast (by norm_num)]; norm_num
  norm_num at *; linarith

/-- For f(x) = 1/2 + x the best histogram with at most 1.36 n^(1/3) bins has less than 0.82 times the
loss G ∫(f|f'|)^(2/3) n^(-2/3) of the taut string, with probability at least 1 - C/n². -/
example : AlmostSure.Sure density fun n X =>
    (n:ℝ)^(2/3:ℝ) * budgetLoss density X ⌊(1.36:ℝ) * (n:ℝ)^(1/3:ℝ)⌋₊ <
      0.8195 * (tautG * TautString.roughness density) :=
  best_partition density_h1 density_monotone
    (fun h => by have := h 0 (by simp); norm_num [density] at this) density_theta
