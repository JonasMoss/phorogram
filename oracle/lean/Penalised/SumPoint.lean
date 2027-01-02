module
public import Penalised.SumDerivative
public import Penalised.ClockDrift
public import Penalised.ProfileLimit
import Mathlib.Tactic

/-! Pointwise convergence of the density-weighted block cost at a positive
differentiability point. -/
open Filter Topology
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Local

theorem weighted_mean_point {f : ℝ → ℝ} {y c p q : ℝ} {w x : ℕ → ℝ} {J : ℕ}
    (hf : H1Density f) (hy : DifferentiableAt ℝ f y) (hfy : 0 < f y)
    (hc : 0 < c) (hw : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)*w n) atTop (𝓝 c))
    (hx : ∀ᶠ n in atTop, 0 ≤ x n ∧ x n < y ∧ y ≤ x n + w n*J ∧ x n+w n*J ≤ 1)
    (hmean : Continuous (fun t => mean t p q J / J)) :
    Tendsto (fun n => f (x n)*(mean (blockSlope f n (x n) (w n) J) p q J / J))
      atTop (𝓝 (f y * (mean (localSlope f c y) p q J / J))) := by
  have h0 : Tendsto w atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun δ hδ => ?_
    filter_upwards [width_window hc (half_pos hδ) hw] with n hn
    rw [Real.dist_eq, sub_zero, abs_of_pos hn.2.1]
    exact hn.2.2.1.trans_lt (half_lt_self hδ)
  have hlen : Tendsto (fun n => w n*J) atTop (𝓝 0) := by
    simpa using h0.mul_const (J:ℝ)
  have hl : Tendsto x atTop (𝓝 y) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [hx, hlen.eventually_lt_const hε] with n hn h
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hn.2.1)]
    linarith [hn.2.2.1]
  have hr : Tendsto (fun n => x n + w n*J) atTop (𝓝 y) := by
    simpa using hl.add hlen
  have hav := shrinking_average hf hy hl hr (by
    filter_upwards [hx] with n hn
    obtain ⟨ha,hb,hd,he⟩ := hn
    exact ⟨ha,hb.le,hd,he,hb.trans_le hd⟩)
  have hfy' : Tendsto (fun n => f (x n)) atTop (𝓝 (f y)) :=
    hy.continuousAt.tendsto.comp hl
  have hcube : Tendsto (fun n : ℕ => n*(w n)^3) atTop (𝓝 (c^3)) := by
    refine (hw.pow 3).congr' (Eventually.of_forall fun n => ?_)
    rw [mul_pow,← Real.rpow_mul_natCast (by positivity)]
    norm_num
  have he : √(c^3 / f y) * deriv f y = localSlope f c y := by
    rw [Real.sqrt_div (by positivity),Real.sqrt_eq_rpow,
      ← Real.rpow_natCast_mul hc.le,localSlope]
    norm_num
    ring
  have hs : Tendsto (fun n => blockSlope f n (x n) (w n) J) atTop
      (𝓝 (localSlope f c y)) := by
    rw [← he]
    exact ((hcube.div hfy' hfy.ne').sqrt).mul hav
  exact hfy'.mul (hmean.continuousAt.tendsto.comp hs)

end OracleCount.Penalised.Local
