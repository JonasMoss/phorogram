module
public import Penalised.Active
public import Penalised.Window
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

/-! Finite-horizon differentiation in mean assuming only almost sure
agreement of the losses of all active tilings. -/

open MeasureTheory Filter Topology
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Local

private theorem near_quarter : ∀ᶠ q : ℝ in 𝓝 0, |q| ≤ 1/4 := by
  filter_upwards [Metric.ball_mem_nhds (0:ℝ) (by norm_num : (0:ℝ) < 1/4)] with q hq
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hq
  exact hq.le

theorem S_deriv_of_active (θ p : ℝ) (n : ℕ) (W : Path) (r : ℝ)
    (ha : ∀ l, Tiles 0 n l → total (cost W θ p 0) l = value θ p 0 n W →
      total (risk W θ) l = r) :
    HasDerivAt (fun q => S θ p n q W) r 0 := by
  apply hasDerivAt_of_quadratic_gap
    (K := 8*(value θ p (1/2) n W - value θ p (-1/2) n W))
    (value_deriv_of_active θ p n W r ha)
  filter_upwards [near_quarter] with q hq
  obtain ⟨hl,hu⟩ := surrogate_bounds θ p hq n W
  have hm : value θ p q n W ≤ value θ p (1/2) n W :=
    value_mono θ p n W (show q ≤ 1/2 by linarith [(abs_le.mp hq).2])
  unfold S
  rw [abs_of_nonneg hl]
  linarith [mul_le_mul_of_nonneg_left hm (sq_nonneg q)]

theorem finite_slope (θ : ℝ) {p : ℝ} (hp : 0 ≤ p) (n : ℕ)
    (ha : ∀ᵐ W ∂wiener, ∃ r : ℝ, ∀ l, Tiles 0 n l →
      total (cost W θ p 0) l = value θ p 0 n W → total (risk W θ) l = r) :
    ∃ r : ℝ, Tendsto (fun q => ∫ W, D θ p q n W ∂wiener) (𝓝[≠] 0) (𝓝 r) := by
  let f : Path → ℝ := fun W => deriv (fun q => S θ p n q W) 0
  have hq : ∀ᶠ q : ℝ in 𝓝[≠] 0, |q| ≤ 1/4 := near_quarter.filter_mono nhdsWithin_le_nhds
  refine ⟨∫ W, f W ∂wiener, tendsto_integral_filter_of_dominated_convergence
    (F := fun q => D θ p q n) (f := f) (cap θ p n) ?_ ?_ (cap_int θ hp n) ?_⟩
  · exact hq.mono fun _ h => (D_int θ hp h n).aestronglyMeasurable
  · exact hq.mono fun _ h => Eventually.of_forall (D_bound θ p h n)
  · filter_upwards [ha] with W hW
    obtain ⟨r,hr⟩ := hW
    have h := S_deriv_of_active θ p n W r hr
    unfold f
    rw [h.deriv]
    exact zero_slope.mp h

end OracleCount.Penalised.Local
