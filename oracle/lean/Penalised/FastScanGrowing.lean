module
public import Penalised.FastScanSquareLaw
import Mathlib.Tactic

/-! Growing endpoint squares. The side T is in units r/u².
The proof controls the loss in the lower tail approximation uniformly
for T tending to infinity with T/u tending to zero. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.ScanSquare
open Real Set Filter Topology MeasureTheory ProbabilityTheory
open OracleCount.Penalised.Local ScanCover ScanRecords

variable {T u v : ℝ}

def retention (T u : ℝ) := (1 - exp (-(4*T))) * exp (-8*(T/u)^2)

theorem retention_nonneg (hT : 0 < T) (u : ℝ) : 0 ≤ retention T u :=
  mul_nonneg (sub_nonneg.mpr (exp_le_one_iff.mpr (by linarith))) (exp_pos _).le

private theorem tail_lower (hu : 0 < u) (hT : 0 < T) (hv : 0 ≤ v) (hb : v ≤ 4*T) :
    exp v * retention T u ≤ (gaussianReal 0 1).real (Ioi (u-v/u)) / prefactor u := by
  rw [tail_integral hu]
  let f := fun z : ℝ => exp v * exp (-z) * exp (-(((z-v)/u)^2)/2)
  have hi : IntegrableOn (fun z => exp v * exp (-z)) (Ioi 0) := (integrableOn_exp_neg_Ioi 0).const_mul (exp v)
  have hj : IntegrableOn f (Ioi 0) := by
    refine hi.mono_nonneg (show Measurable f by unfold f; fun_prop).aestronglyMeasurable ?_ ?_
    · exact Eventually.of_forall fun z => by change 0 ≤ f z; unfold f; positivity
    filter_upwards with z
    unfold f
    exact mul_le_of_le_one_right (by positivity)
      (exp_le_one_iff.mpr (by linarith [sq_nonneg ((z-v)/u)]))
  have hsub : Ioc 0 (4*T) ⊆ Ioi (0:ℝ) := fun _ h => h.1
  refine le_trans ?_ (setIntegral_mono_set hj
    (Eventually.of_forall fun z => by change 0 ≤ f z; unfold f; positivity)
    (Eventually.of_forall (fun _ h => hsub h)))
  have ht : 0 ≤ 4*T := by positivity
  have he := intervalIntegral.integral_Ioi_sub_Ioi (integrableOn_exp_neg_Ioi 0) ht
  rw [intervalIntegral.integral_of_le ht,integral_exp_neg_Ioi_zero,integral_exp_neg_Ioi] at he
  unfold retention
  rw [← mul_assoc,he,← integral_const_mul,← integral_mul_const]
  refine setIntegral_mono_on ((hi.mono_set hsub).mul_const _) (hj.mono_set hsub)
    measurableSet_Ioc ?_
  intro z hz
  refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by positivity)
  have hsq := pow_le_pow_left₀ (abs_nonneg (z-v))
    (show |z-v| ≤ 4*T from abs_le.mpr ⟨by linarith [hz.1],by linarith [hz.2]⟩) 2
  rw [sq_abs] at hsq
  field_simp
  nlinarith

private theorem compensated (hu : 0 < u) (hT : 0 < T) (hv : 0 ≤ v) :
    (exp v - exp (-(4*T)) * exp (2*v)) * retention T u ≤
      (gaussianReal 0 1).real (Ioi (u-v/u)) / prefactor u := by
  rcases le_total v (4*T) with h|h
  · exact (mul_le_mul_of_nonneg_right (sub_le_self _ (by positivity))
      (retention_nonneg hT u)).trans (tail_lower hu hT hv h)
  refine le_trans (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ?_)
    (retention_nonneg hT u)) (div_nonneg measureReal_nonneg (prefactor_pos hu).le)
  rw [← exp_add]
  exact exp_le_exp.mpr (by linarith)


private theorem peak_second (hT : 0 < T) :
    Integrable (fun W => exp (2*peak (-1/2) T W)) wiener ∧
    (∫ W, exp (2*peak (-1/2) T W) ∂wiener) ≤ 2 * exp (2*T) := by
  have h (W : Path) : exp (2*peak (-1/2) T W) ≤ exp (2*peak 0 T W) := by
    refine exp_le_exp.mpr (mul_le_mul_of_nonneg_left (peak_le W hT.le ?_) (by norm_num))
    intro x hx
    linarith [le_peak W 0 hx.1 hx.2,hx.1]
  have hi := (peak_exp hT 2).mono_nonneg
    (measurable_exp.comp (measurable_const.mul
      (measurable_peak (-1/2) T))).aestronglyMeasurable
    (Eventually.of_forall fun _ => (exp_pos _).le) (Eventually.of_forall h)
  refine ⟨hi,(integral_mono hi (peak_exp hT 2) h).trans ?_⟩
  have hb := (peak_moment hT (2*√T)).2
  simp only [mul_assoc,mul_div_cancel₀ _ (sqrt_pos.mpr hT).ne',
    mul_pow,sq_sqrt hT.le] at hb
  convert hb using 3
  ring

private abbrev pair := wiener.prod wiener

private def value (T : ℝ) (p : Path × Path) :=
  peak (-1/2) T p.1 + peak (-1/2) T p.2

private theorem value_meas (T : ℝ) : Measurable (value T) :=
  ((measurable_peak ..).comp measurable_fst).add ((measurable_peak ..).comp measurable_snd)

private theorem second (hT : 0 < T) :
    Integrable (fun p => exp (2*value T p)) pair ∧
    exp (-(4*T)) * (∫ p, exp (2*value T p) ∂pair) ≤ 4 := by
  obtain ⟨hi,hb⟩ := peak_second hT
  simp only [value,mul_add,exp_add]
  refine ⟨hi.mul_prod hi, ?_⟩
  rw [integral_prod_mul (fun W => exp (2*peak (-1/2) T W))
    (fun W => exp (2*peak (-1/2) T W))]
  refine (mul_le_mul_of_nonneg_left (mul_self_le_mul_self
    (integral_nonneg fun _ => (exp_pos _).le) hb) (exp_pos _).le).trans_eq ?_
  rw [show 2 * exp (2*T) * (2*exp (2*T)) = 4 * (exp (2*T) * exp (2*T)) by ring,
    mul_left_comm, ← exp_add, ← exp_add, show -(4*T)+(2*T+2*T) = 0 by ring,
    exp_zero,mul_one]

theorem lower (hT : 0 < T) (hu : 0 < u) :
    ((factor T)^2 - 4) * retention T u ≤ law.real (curved T u) / prefactor u := by
  let S : Set Sample := {p | u - value T p.1/u < p.2}
  have hs : MeasurableSet S := measurableSet_lt
    (measurable_const.sub (((value_meas T).comp measurable_fst).div_const _)) measurable_snd
  have hi : Integrable (S.indicator (1 : Sample → ℝ)) law := (integrable_const _).indicator hs
  refine le_trans ?_ (div_le_div_of_nonneg_right
    (show law.real S ≤ law.real (curved T u) from measureReal_mono (inner hT.le hu))
    (prefactor_pos hu).le)
  rw [← integral_indicator_one hs, integral_prod _ hi, ← integral_div]
  have he : Integrable (fun W => exp (peak (-1/2) T W)) wiener := by
    by_contra h
    have e : factor T = 0 := integral_undef h
    linarith [(factor_bounds hT).1]
  have hv : Integrable (fun p => exp (value T p)) pair := by
    simp only [value,exp_add]
    exact he.mul_prod he
  have hf : (factor T)^2 = ∫ p, exp (value T p) ∂pair := by
    simp only [value,exp_add]
    rw [integral_prod_mul (fun W => exp (peak (-1/2) T W))
      (fun W => exp (peak (-1/2) T W)),sq]
    rfl
  obtain ⟨hj,hk⟩ := second hT
  refine le_trans (mul_le_mul_of_nonneg_right (sub_le_sub_left hk _) (retention_nonneg hT u)) ?_
  rw [hf, ← integral_const_mul, ← integral_sub hv (hj.const_mul _), ← integral_mul_const]
  refine integral_mono_ae ((hv.sub (hj.const_mul _)).mul_const _)
    (hi.integral_prod_left.div_const _) ?_
  have hz : ∀ᵐ W : Path ∂wiener, 0 ≤ peak (-1/2) T W := by
    filter_upwards [wiener_brownian.toIsPreBrownianReal.eval_zero_ae_eq_zero] with W hw
    have h0 : W 0 = 0 := hw
    simpa [h0] using peak_mono W (-1/2) le_rfl hT.le
  filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae hz,
    measurePreserving_snd.quasiMeasurePreserving.ae hz] with p h₁ h₂
  change _ ≤ (∫ x, (Ioi (u-value T p/u)).indicator (1 : ℝ → ℝ) x ∂gaussianReal 0 1) / _
  rw [integral_indicator_one measurableSet_Ioi]
  exact compensated hu hT (add_nonneg h₁ h₂)


theorem growing_limit {T u : ℕ → ℝ} (hT : Tendsto T atTop atTop)
    (hu : Tendsto u atTop atTop) (ht : Tendsto (fun n => T n/u n) atTop (𝓝 0)) :
    Tendsto (fun n => law.real (curved (T n) (u n)) / prefactor (u n) / (T n)^2)
      atTop (𝓝 (1/4)) := by
  have hf : Tendsto (fun n => factor (T n)^2 / (T n)^2) atTop (𝓝 (1/4)) := by
    simpa only [Function.comp_def, div_pow, one_pow, show (2:ℝ)^2 = 4 by norm_num]
      using (factor_limit.comp hT).pow 2
  have hg : Tendsto (fun n => exp (-(4*T n))) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (hT.const_mul_atTop (by norm_num : (0:ℝ) < 4)))
  have hr : Tendsto (fun n => retention (T n) (u n)) atTop (𝓝 1) := by
    have hh := (continuous_exp.continuousAt.tendsto.comp ((ht.pow 2).const_mul (-8)))
    simpa [retention,Function.comp_def] using (hg.const_sub 1).mul hh
  have he : Tendsto (fun n => exp ((T n/u n)^2)) atTop (𝓝 1) := by
    simpa [Function.comp_def] using continuous_exp.continuousAt.tendsto.comp (ht.pow 2)
  have hl := (hf.sub ((tendsto_const_nhds (x := (4:ℝ))).div_atTop
    (hT.atTop_mul_atTop₀ hT))).mul hr
  have hh := hf.mul he
  rw [sub_zero,mul_one] at hl
  rw [mul_one] at hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hh ?_ ?_
  · filter_upwards [hT.eventually (eventually_gt_atTop 0),
      hu.eventually (eventually_gt_atTop 0)] with n hn hm
    refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right (lower hn hm) (sq_nonneg (T n)))
    rw [← sq, ← sub_div, div_mul_eq_mul_div]
  filter_upwards [hT.eventually (eventually_gt_atTop 0),
    hu.eventually (eventually_gt_atTop 0)] with n hn hm
  refine (div_le_div_of_nonneg_right (upper hn hm) (sq_nonneg (T n))).trans_eq ?_
  rw [div_mul_eq_mul_div]

/-- One-sided asymptotic for mesoscopic squares, with no fixed-core
restriction. The ratio u²q/r must diverge but remain o(u). -/
theorem wiener_growing_box {a r q u : ℕ → ℝ}
    (hu : Tendsto u atTop atTop)
    (hT : Tendsto (fun n => u n ^ 2 * q n / r n) atTop atTop)
    (ht : Tendsto (fun n => u n * q n / r n) atTop (𝓝 0))
    (hr : ∀ᶠ n in atTop, 0 < r n) (ha : ∀ᶠ n in atTop, q n ≤ a n) :
    Tendsto (fun n => wiener.real (box (a n) (r n) (q n) (u n)) /
      prefactor (u n) / (u n ^ 2 * q n / r n)^2) atTop (𝓝 (1/4)) := by
  have h := growing_limit hT hu (ht.congr' (by
    filter_upwards [hu.eventually (eventually_gt_atTop 0)] with n hn
    field_simp))
  refine h.congr' ?_
  filter_upwards [hu.eventually (eventually_gt_atTop 0),hT.eventually (eventually_gt_atTop 0),
    hr,ha] with n hn htn hrn han
  have eq : r n * (u n ^ 2 * q n / r n) / u n ^ 2 = q n := by field_simp
  rw [← box_prob htn hrn hn (a := a n) (eq.le.trans han),eq]

end OracleCount.Penalised.Extreme.Fast.ScanSquare
