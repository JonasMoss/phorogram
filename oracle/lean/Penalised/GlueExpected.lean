module
public import Penalised.GlueMeas
public import Penalised.GlueMean
import Mathlib.Tactic

/-! The sample-only global near-maximiser attains the sharp expected loss
on any fixed positive patch strictly inside the unit interval. -/
open MeasureTheory Set Filter Topology
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Local

variable {f : ℝ → ℝ} {a b c p δ : ℝ} {w : ℕ → ℝ}

theorem patch_mise_limit (hf : H1Density f) (ha : 0<a) (hab : a<b) (hb : b<1)
    (hpos : ∀ y ∈ Icc a b, 0 < f y) (hc : 0<c) (hp : 0≤p) (hd : 0<δ)
    (hw : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)*w n) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) *
      ∫ X, (∫ t in a..b, (f t - histogram X (estimator n (w n) p δ X) t)^2)
        ∂iidLaw (densLaw f) n) atTop (𝓝 (patchLoss f a b c p/c)) := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).comp tendsto_natCast_atTop_atTop
  have hw₀ : Tendsto w atTop (𝓝 0) := by
    apply (hw.div_atTop ht).congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact mul_div_cancel_left₀ _ (by positivity)
  obtain ⟨M,hM,hbounds⟩ := estimator_rate hf hc hp hd hw
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨η,hη,hmean⟩ := mean_close (L := patchLoss f a b c p/c) hM (half_pos he)
  have hlim := patch_risk_limit (δ := fun _ => δ) hf ha hab hb hpos hc hp hw
    (by simpa using hw₀.mul_const δ) (half_pos (half_pos he)) hη
  filter_upwards [hlim,hbounds,width_window hc zero_lt_one hw] with n hn hbound hwidth
  obtain ⟨hcode,hmax⟩ := estimator_spec n hwidth.2.1 hwidth.2.2.1 hp hd
  have := hf.prob
  have : IsProbabilityMeasure (iidLaw (densLaw f) n) := by unfold iidLaw; infer_instance
  have hm := (patch_measurable hcode hf ha.le hab.le hb.le).const_mul ((n:ℝ)^(2/3:ℝ))
  rw [Real.dist_eq,← integral_const_mul]
  refine lt_of_le_of_lt (hmean hbound hm ?_ ?_) (half_lt_self he)
  · intro X
    refine ⟨mul_nonneg (by positivity)
      (intervalIntegral.integral_nonneg_of_forall hab.le (fun _ => sq_nonneg _)),?_⟩
    unfold scaledLoss histLoss
    simp_rw [show ∀ t, (histogram X (estimator n (w n) p δ X) t - f t)^2 =
      (f t - histogram X (estimator n (w n) p δ X) t)^2 by intro t; ring]
    exact mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_interval ha.le hab.le hb.le
      (ae_of_all _ (fun _ => sq_nonneg _)) (glue_patch_int hf (hmax X).valid.1 X)) (by positivity)
  · refine (measureReal_mono ?_).trans hn
    intro X hx hok
    exact (not_lt_of_ge (hok _ (hmax X))) hx

end OracleCount.Penalised.Local
