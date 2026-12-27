module
public import Penalised.Cancel
public import Penalised.FiniteSlope
import Mathlib.Tactic

open MeasureTheory Filter Topology
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Local

/-- Almost sure agreement of the losses, separately on each integer horizon. -/
def Agreement (θ p : ℝ) : Prop :=
  ∀ n : ℕ, ∀ᵐ W ∂wiener, ∃ r : ℝ, ∀ l, Tiles 0 n l →
    total (cost W θ p 0) l = value θ p 0 n W → total (risk W θ) l = r

theorem mean_S_limit (θ : ℝ) (p : ℝ) {q : ℝ} (_hq : |q| ≤ 1/4) :
    Tendsto (fun n : ℕ => (∫ W, S θ p n q W ∂wiener) / n) atTop (𝓝 (J θ p q)) := by
  simpa only [S, J, mean, integral_const_mul, mul_div_assoc] using
    (mean_limit_signed (θ/(1-q)) (p/(1-q)) (show |(0:ℝ)| ≤ 1/2 by norm_num)).const_mul (1-q)

theorem mean_D_limit (θ : ℝ) (p : ℝ) {q : ℝ} (hq : |q| ≤ 1/4) :
    Tendsto (fun n : ℕ => (∫ W, D θ p q n W ∂wiener) / n) atTop
      (𝓝 ((J θ p q - J θ p 0)/q)) := by
  have hz : |(0:ℝ)| ≤ 1/4 := by norm_num
  apply (((mean_S_limit θ p hq).sub (mean_S_limit θ p hz)).div_const q).congr'
  filter_upwards with n
  simp only [D, integral_div, integral_sub (S_int θ p hq n) (S_int θ p hz n)]
  ring

/-- A summable bound on the four costs on the failure event suffices.
The majorant can cover a nonmeasurable set of failures. -/
theorem deriv_of_summable_cuts (θ : ℝ) (p : ℝ) (ha : Agreement θ p)
    (B : ℕ → Path → ℝ) (hi : ∀ n, Integrable (B n) wiener)
    (hB : ∀ n, ∀ᵐ W ∂wiener, 0 ≤ B n W ∧ (¬ Good θ p n W → fourCap θ p n W ≤ B n W))
    (hb : Summable (fun n => ∫ W, B n W ∂wiener)) :
    ∃ c, HasDerivAt (J θ p) c 0 ∧ HasDerivAt (H θ p) c 0 := by
  choose r hr using fun n => finite_slope θ p n (ha n)
  have hq : ∀ᶠ q in 𝓝[≠] (0:ℝ), |q| ≤ 1/4 := by
    apply Eventually.filter_mono nhdsWithin_le_nhds
    filter_upwards [Metric.ball_mem_nhds (0:ℝ) (by norm_num : (0:ℝ) < 1/4)] with q h
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at h
    exact h.le
  have hj : HasDerivAt (J θ p) (r 1 - r 0 + ∑' n, second r n) 0 :=
    zero_slope.mpr (slope_series (F := fun q n => ∫ W, D θ p q n W ∂wiener) hr
      (hq.mono fun _ h => mean_D_limit θ p h) hb
      (hq.mono fun _ h n => second_bound θ p h n (B := B) (hi n) (hB n)))
  exact ⟨_,hj,H_deriv θ p hj⟩

end OracleCount.Penalised.Local
