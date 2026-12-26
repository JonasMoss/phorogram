module
public import Penalised.SumPoint
public import Penalised.SumContinuous
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic

/-! At an interior density zero the derivative vanishes. The weighted
cost converges even when the individual slopes are unbounded. -/
open Filter Topology Set
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Local

theorem weighted_mean_point_all {f : ℝ → ℝ} {y c p q : ℝ} {w x : ℕ → ℝ} {J : ℕ}
    (hf : H1Density f) (hy : DifferentiableAt ℝ f y) (hy' : y ∈ Ioo (0:ℝ) 1)
    (hc : 0 < c) (hw : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)*w n) atTop (𝓝 c))
    (hx : ∀ᶠ n in atTop, 0 ≤ x n ∧ x n < y ∧ y ≤ x n + w n*J ∧ x n+w n*J ≤ 1)
    (hp : 0 ≤ p) (hq : |q| ≤ 1/2) :
    Tendsto (fun n => f (x n)*(mean (blockSlope f n (x n) (w n) J) p q J / J))
      atTop (𝓝 (f y * (mean (localSlope f c y) p q J / J))) := by
  rcases (hf.nonneg _ (Ioo_subset_Icc_self hy')).eq_or_lt with hz|hz
  swap
  · exact weighted_mean_point hf hy hz hc hw hx (mean_continuous hp hq J)
  have hmin : IsLocalMin f y := by
    filter_upwards [Ioo_mem_nhds hy'.1 hy'.2] with t ht
    exact hz.symm.trans_le (hf.nonneg _ (Ioo_subset_Icc_self ht))
  rw [← hz, zero_mul]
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
  rw [hmin.deriv_eq_zero] at hav
  rw [← hz] at hfy'
  have ht := (((hcube.mul (hav.pow 2)).div_const 6).add
    (hfy'.mul_const (p + 3600*V))).const_mul 4
  simp only [zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,zero_div,zero_mul,add_zero] at ht
  refine squeeze_zero_norm' ?_ ht
  filter_upwards [hx,hw.eventually_const_lt hc] with n hn hw'
  have hpos : 0 < w n := pos_of_mul_pos_right hw' (by positivity)
  have hn₀ := hf.nonneg _ (show x n ∈ Icc (0:ℝ) 1 from ⟨hn.1,hn.2.1.le.trans hy'.2.le⟩)
  rw [norm_mul,Real.norm_of_nonneg hn₀]
  refine (mul_le_mul_of_nonneg_left (mean_div_bound _ hp hq J) hn₀).trans ?_
  have hs : f (x n) * blockSlope f n (x n) (w n) J ^ 2 ≤
      n*(w n)^3*cellAverage (deriv f) (x n) (x n+w n*J)^2 := by
    rcases hn₀.eq_or_lt with h|h
    · rw [← h,zero_mul]; positivity
    rw [blockSlope,mul_pow,Real.sq_sqrt (by positivity),← mul_assoc,mul_div_cancel₀ _ h.ne']
  unfold slopeCap
  linarith only [hs]

end OracleCount.Penalised.Local
