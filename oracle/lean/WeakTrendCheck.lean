import WeakTrend.Main
import WeakTrend.ShapeRatio
import WeakTrend.Grid
import WeakTrend.BridgeMean
import Mathlib.Tactic

/-! Audit of the results for weak trends, with examples. Run with
`lake env lean oracle/lean/WeakTrendCheck.lean`. The examples have b_n = 1/(n+1) and no seed. The
shapes are the line and one wave. -/

open MeasureTheory Filter OracleCount OracleCount.WeakTrend OracleCount.GeneralPilot
open scoped ENNReal Topology
noncomputable section

#print axioms cubes_tendsto
#print axioms oracle_limit
#print axioms one_risk
#print axioms two_point
#print axioms ratio_lower
#print axioms ratio_upper
#print axioms ratio_five
#print axioms cross_loss
#print axioms cross_oracle
#print axioms shape_limit
#print axioms zeroLoss_pos
#print axioms zeroLoss_line
#print axioms shape_ratio
#print axioms grid_one
#print axioms grid_risk
#print axioms bridge_cov
#print axioms free_prob
#print axioms zeros_law
#print axioms bridge_loss
#print axioms gaps_bridge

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

/-! ### One wave -/

/-- The shape cos(2πx). -/
def wave (x : ℝ) : ℝ := Real.cos (2*Real.pi*x)

theorem wave_shape : Shape (2*Real.pi) wave where
  lip x y := by
    have h := Real.abs_cos_sub_cos_le (2*Real.pi*x) (2*Real.pi*y)
    rwa [← mul_sub, abs_mul, abs_of_pos Real.two_pi_pos] at h
  mean := by
    have h := intervalIntegral.integral_comp_mul_left (a := 0) (b := 1) Real.cos Real.two_pi_pos.ne'
    unfold wave
    rw [h, integral_cos]; simp

theorem wave_power : 0 < power wave := by
  unfold power wave
  refine intervalIntegral.integral_pos zero_lt_one (by fun_prop) (fun x _ => sq_nonneg _)
    ⟨0, by simp, by simp⟩

/-- For one wave the risk of the oracle is about D b_n², and D is positive. -/
example : 0 < zeroLoss wave ∧ Tendsto (fun n => oracleRisk (tilt wave (weakSlope n)) n /
    weakSlope n ^ 2) atTop (𝓝 (zeroLoss wave)) :=
  ⟨zeroLoss_pos wave_shape wave_power, shape_limit wave_shape weakSlope_ne weakSlope_zero⟩

/-- The price of the sign for one wave. -/
example : Tendsto (fun n => ⨅ q : {q : (Fin n → ℝ) → Unit → ℝ → ℝ // Est q},
    worst (Measure.dirac ()) (tilt wave (weakSlope n)) (tilt wave (-weakSlope n))
      (oracleRisk (tilt wave (weakSlope n)) n) (oracleRisk (tilt wave (-weakSlope n)) n) q.1) atTop
      (𝓝 (ENNReal.ofReal (power wave/zeroLoss wave))) :=
  shape_ratio wave_shape wave_power weakSlope_ne weakSlope_zero _

/-- For the line with slope 1/(n+1) the grid with 4n cells has b_n G < 4, so its oracle has the
risk of one bin. -/
example (n : ℕ) (hn : 0 < n) : ∫ X, SharpRisk.gridLoss (tilt (fun x => x - 1/2) (weakSlope n)) X (n*4)
    ∂sampleLaw (tilt (fun x => x - 1/2) (weakSlope n)) n = weakSlope n ^ 2 * (1/12) := by
  have h0 : (0:ℝ) < n := by exact_mod_cast hn
  have h2 : 0 ≤ weakSlope n := by unfold weakSlope; positivity
  rw [← line_power]
  refine grid_risk line_shape ?_ hn (by omega) (Dvd.intro _ rfl) ?_
  · rw [abs_of_nonneg h2, mul_one, weakSlope, div_lt_one (by positivity)]; linarith
  · rw [abs_of_nonneg h2, mul_one, weakSlope, one_div_mul_eq_div, div_le_iff₀ (by positivity)]
    push_cast; linarith

/-! ### The Brownian bridge -/

/-- For the line the mean loss between the zeros of a Brownian bridge is 1/60. -/
example : ∫ W, (∫ x in (0:ℝ)..1, ((x-1/2) - avg (fun x => x-1/2) (lastZero W x) (nextZero W x))^2)
    ∂Penalised.Local.wiener = 1/60 :=
  (bridge_loss line_shape).trans zeroLoss_line

/-- A function of the bin around a uniform point, for the line with slope 1/(n+1). -/
example : Tendsto (fun n : ℕ => if hn : 0 < n then
    ∫ X, ∑ e ∈ crossBins (fun x => x-1/2) (weakSlope n) hn X, (e.2-e.1)*(1/(1+(e.2-e.1)^2))
      ∂sampleLaw (tilt (fun x => x-1/2) (weakSlope n)) n else 0) atTop
    (𝓝 (∫ W, (∫ x in (0:ℝ)..1, 1/(1+(nextZero W x - lastZero W x)^2)) ∂Penalised.Local.wiener)) := by
  have h (u : ℝ) : 0 < 1+u^2 := by positivity
  refine gaps_bridge (ψ := fun s t => 1/(1+(t-s)^2)) (C := 1) line_shape weakSlope_zero
    ?_ (fun s t => by positivity) fun s t => ?_
  · exact continuous_const.div (show Continuous fun p : ℝ × ℝ => 1+(p.2-p.1)^2 by fun_prop)
      fun p => (h _).ne'
  · rw [div_le_one (h _)]; linarith [sq_nonneg (t-s)]
