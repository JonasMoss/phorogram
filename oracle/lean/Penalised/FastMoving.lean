module
public import Penalised.FastMovingMatch
public import Penalised.FastMovingCost
import Mathlib.Tactic

/-! Loss and expected risk as the price approaches one from below. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast
open Real MeasureTheory Set Filter Topology
open scoped Classical

variable {f g : ℝ → ℝ} {α γ M : ℝ} {w b ε : ℕ → ℝ} {E : Fit}
local notation "Λ" => Fast.gap w
local notation "d" => countScale (Fast.gap w)
local notation "μ" => iidLaw (densLaw f)

theorem Margin.lower_band (hb : Margin w b) : PriceBand (fun n => 1-b n) := by
  refine ⟨1/16,by norm_num,by norm_num,?_⟩
  filter_upwards [hb.pos,hb.zero.eventually (ge_mem_nhds (by norm_num : (0:ℝ)<1/4))]
    with n hp hs
  exact ⟨by linarith,by linarith⟩

theorem Model.moving_limit (h : Model f g α M) (hw : Dense w) (hg : 0 ≤ γ)
    (hb : Margin w b) (he : PriceRows f α w (fun n => 1-b n) E) (hmix : LightMix w ε) :
    ConvergesProb μ (fun n X => (d n)^2*powerLoss γ (ε n) f X (E n X))
      (3 * allocation f g γ / 2) := by
  have := h.dens.prob
  rw [convergesProb_iff]
  have ht := probFilter_fst μ
  obtain ⟨hbias,hn⟩ := h.moving_components hw hg le_rfl hb he (h.moving_match hw hb le_rfl)
  obtain ⟨K,hk,hpow⟩ := power_modulus (γ-1)
  obtain ⟨C,B,_,_,hrel⟩ := hw.relative h.dens h.means h.a_pos h.A_pos
  have hprob : ∀ᶠ z in probFilter μ, Relative f z.2 (w z.1) (C*relativeRate w z.1) := by
    change Tendsto (fun n => (μ n).real {X | ¬ Relative f X (w n) (C*relativeRate w n)})
      atTop (𝓝 0)
    exact squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) hrel
      (tendsto_const_nhds.div_atTop
        ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp (tendsto_natCast_atTop_atTop (R := ℝ))))
  have hr : Tendsto (fun n => C*relativeRate w n) atTop (𝓝 0) := by
    simpa using hw.relative_zero.const_mul C
  have hraw : Tendsto (fun z => (d z.1)^2 * realized γ f z.2 (E z.1 z.2)) (probFilter μ)
      (𝓝 (3 * allocation f g γ / 2)) := by
    have hr' : Tendsto (fun z => C*relativeRate w z.1) (probFilter μ) (𝓝 0) := hr.comp ht
    have hlo := hbias.add (((hr'.const_mul K).const_sub 1).mul hn)
    have hhi := hbias.add (((hr'.const_mul K).const_add 1).mul hn)
    rw [mul_zero,sub_zero,one_mul] at hlo
    rw [mul_zero,add_zero,one_mul] at hhi
    rw [show 3 * allocation f g γ / 2 = allocation f g γ/2 + allocation f g γ by ring]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_ <;>
      filter_upwards [hprob,(probFilter_ae μ he),
        ht.eventually (eventually_ge_atTop 2),
        hr'.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2)),
        ht.eventually (hw.gap_top.eventually (eventually_gt_atTop 0)),
        ht.eventually (hw.scales.count_top.eventually (eventually_gt_atTop 0))]
        with z hx hfit hnum hr hL hd
    · exact (realized_sandwich h.dens h.means h.a_pos hnum hg hk hpow hr.le hx hfit.valid
        hd hL (scale_identity z.1 hL)).1
    exact (realized_sandwich h.dens h.means h.a_pos hnum hg hk hpow hr.le hx hfit.valid
      hd hL (scale_identity z.1 hL)).2

  obtain ⟨m,U,hm,h1,hm',hu,hf⟩ := power_range h.dens.cont h.regular.pos h.a_pos h.A
  obtain ⟨K,hK,hk⟩ := curvature_cap hm (h1.1.trans h1.2) γ
  have hsmall := (hmix.small.const_mul (2*K*U*U)).comp ht
  rw [mul_zero] at hsmall
  have hlo := hraw.sub hsmall
  have hhi := hraw.add hsmall
  rw [sub_zero] at hlo
  rw [add_zero] at hhi
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_ <;>
    filter_upwards [(probFilter_ae μ he),hprob,ht.eventually hmix.valid,
      ht.eventually (hr.eventually (ge_mem_nhds (by norm_num : (0:ℝ)<1/2)))] with z hz hx hmz hrz
  all_goals
    obtain ⟨hl,hu'⟩ := abs_le.mp (power_loss_good h.dens.cont h.means h.a_pos hg hm
      h1 hm' hu hf hK hk hrz hx hz.valid hmz).1
    simp only [Function.comp_apply]
    linarith only [mul_le_mul_of_nonneg_left hl (sq_nonneg (d z.1)),
      mul_le_mul_of_nonneg_left hu' (sq_nonneg (d z.1))]

/-- The scaled loss converges in mean absolute error. At zero power,
mix with uniform density to avoid the empty-bin singularity. -/
theorem Model.moving_mean_abs (h : Model f g α M) (hw : Dense w) (hg : 0 ≤ γ)
    (hb : Margin w b) (he : PriceRows f α w (fun n => 1-b n) E)
    (hm : LightMix w ε) (hz : γ = 0 → ε = fun n : ℕ => 1/(n:ℝ))
    (hmeas : MeasurablePower f γ ε E) :
    (∀ᶠ n in atTop, Integrable (fun X => powerLoss γ (ε n) f X (E n X)) (μ n)) ∧
    Tendsto (fun n => ∫ X, |(d n)^2 * powerLoss γ (ε n) f X (E n X) -
      3 * allocation f g γ / 2| ∂μ n) atTop (𝓝 0) := by
  have hband := hb.lower_band
  have hprob := h.moving_limit hw hg hb he hm
  rcases hg.eq_or_lt with h0|hg'
  · subst γ
    have hε := hz rfl
    subst ε
    exact h.band_smooth_mean_abs hw hband he hprob hmeas
  exact h.band_power_mean_abs hg' hw hband he hm hprob hmeas

theorem Model.expected_moving (h : Model f g α M) (hw : Dense w) (hg : 0 ≤ γ)
    (hb : Margin w b) (he : PriceRows f α w (fun n => 1-b n) E)
    (hm : LightMix w ε) (hz : γ = 0 → ε = fun n : ℕ => 1/(n:ℝ))
    (hmeas : MeasurablePower f γ ε E) :
    Tendsto (fun n => (d n)^2 * ∫ X, powerLoss γ (ε n) f X (E n X) ∂μ n)
      atTop (𝓝 (3 * allocation f g γ / 2)) := by
  obtain ⟨hi,ht⟩ := h.moving_mean_abs hw hg hb he hm hz hmeas
  exact mean_of_abs h.dens hi ht

/-- Raw empirical heights for every strictly positive evaluation power. -/
theorem Model.expected_moving_raw (h : Model f g α M) (hw : Dense w) (hg : 0 < γ)
    (hb : Margin w b) (he : PriceRows f α w (fun n => 1-b n) E)
    (hmeas : ∀ᶠ n in atTop, AEStronglyMeasurable (fun X => realized γ f X (E n X)) (μ n)) :
    Tendsto (fun n => (d n)^2 * ∫ X, realized γ f X (E n X) ∂μ n)
      atTop (𝓝 (3 * allocation f g γ / 2)) := by
  simpa only [powerLoss_zero] using h.expected_moving hw hg.le hb he
    (LightMix.raw w) (fun h0 => (hg.ne' h0).elim) (by simpa [MeasurablePower] using hmeas)

/-- A sample-only choice with no extra measurability or moment hypotheses. -/
theorem Model.estimator_moving (h : Model f g α M) (hw : Dense w) (hg : 0 ≤ γ)
    (hb : Margin w b) (hm : LightMix w ε)
    (hz : γ = 0 → ε = fun n : ℕ => 1/(n:ℝ)) :
    Tendsto (fun n => (d n)^2 * ∫ X, powerLoss γ (ε n) f X
      (powerEstimator α w (fun i => (1-b i)*Fast.gap w i) n X) ∂μ n)
      atTop (𝓝 (3 * allocation f g γ / 2)) := by
  have hpos : ∀ᶠ n in atTop, 0 ≤ (1-b n)*Fast.gap w n := by
    filter_upwards [hb.zero.eventually (ge_mem_nhds zero_lt_one),
      hw.gap_top.eventually (eventually_ge_atTop 0)] with n h1 h2
    exact mul_nonneg (sub_nonneg.mpr h1) h2
  have hP := powerEstimator_rows (price := fun i => (1-b i)*Fast.gap w i) h.power hw hpos
  refine h.expected_moving hw hg hb ?_ hm hz ?_
  · filter_upwards [hP] with n hn
    exact ae_of_all _ hn.2
  filter_upwards [hP] with n hn
  exact (coded_power_measurable hn.1 γ (ε n) f).aestronglyMeasurable

/-- Mean integrated squared error, without smoothing. -/
theorem Model.expected_moving_l2 (h : Model f g α M) (hw : Dense w)
    (hb : Margin w b) (he : PriceRows f α w (fun n => 1-b n) E) (hm : MeasurableLoss f E) :
    Tendsto (fun n => (d n)^2 * ∫ X, histLoss f X (E n X) ∂μ n)
      atTop (𝓝 (3 * allocation f g 1 / 2)) := by
  have heq : ∀ᶠ n in atTop, (fun X => realized 1 f X (E n X)) =ᵐ[μ n]
      (fun X => histLoss f X (E n X)) := by
    filter_upwards [he] with n hn
    filter_upwards [hn] with X hx
    exact realized_one h.dens.cont hx.valid.1 X
  have hmeas : ∀ᶠ n in atTop, AEStronglyMeasurable (fun X => realized 1 f X (E n X)) (μ n) := by
    filter_upwards [heq,hm] with n hn hm'
    exact hm'.congr hn.symm
  apply (h.expected_moving_raw hw zero_lt_one hb he hmeas).congr'
  filter_upwards [heq] with n hn
  exact congrArg ((d n)^2 * ·) (integral_congr_ae hn)

/-- Twice forward KL after mixing the selected histogram with mass 1/n. -/
theorem Model.expected_moving_smooth (h : Model f g α M) (hw : Dense w)
    (hb : Margin w b) (he : PriceRows f α w (fun n => 1-b n) E)
    (hm : ∀ᶠ n in atTop, AEStronglyMeasurable (fun X => smoothDev f X (E n X)) (μ n)) :
    Tendsto (fun n => (d n)^2 * ∫ X, smoothDev f X (E n X) ∂μ n)
      atTop (𝓝 (3 * allocation f g 0 / 2)) :=
  h.expected_moving hw (γ := 0) le_rfl hb he hw.uniform_mix (fun _ => rfl) hm

end OracleCount.Penalised.Extreme.Fast
