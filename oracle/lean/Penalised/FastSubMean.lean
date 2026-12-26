module
public import Penalised.FastHalf
public import Penalised.FastEstimator
import Mathlib.Tactic

/-! Exact mean risk for price sequences converging strictly between half and one. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast
open Real MeasureTheory Set Filter Topology

variable {f g : ℝ → ℝ} {α γ M q s : ℝ} {w p ε : ℕ → ℝ} {E : Fit}
local notation "d" => countScale (Fast.gap w)
local notation "μ" => iidLaw (densLaw f)

/-- The scaled loss converges in mean absolute error. At zero power,
mix with uniform density to avoid the empty-bin singularity. -/
theorem Model.subcritical_mean_abs (h : Model f g α M) (hw : Dense w) (hg : 0 ≤ γ)
    (hq : 1/2 < q) (hq' : q < 1) (hs : 0 < s) (heff : 2*q-1 = s^3)
    (hp : Tendsto p atTop (𝓝 q)) (he : PriceRows f α w p E)
    (hm : LightMix w ε) (hz : γ = 0 → ε = fun n : ℕ => 1/(n:ℝ))
    (hmeas : MeasurablePower f γ ε E) :
    (∀ᶠ n in atTop, Integrable (fun X => powerLoss γ (ε n) f X (E n X)) (μ n)) ∧
    Tendsto (fun n => ∫ X, |(d n)^2 * powerLoss γ (ε n) f X (E n X) -
      (allocation f g γ/2)*(s^2+2/s)| ∂μ n) atTop (𝓝 0) := by
  have hband := priceBand_of_limit hq hq' hp
  have hprob := h.subcritical_limit hw hg hq hq' hs heff hp he hm
  rcases hg.eq_or_lt with h0|hg'
  · subst γ
    have hε := hz rfl
    subst ε
    exact h.band_smooth_mean_abs hw hband he hprob hmeas
  exact h.band_power_mean_abs hg' hw hband he hm hprob hmeas

theorem Model.expected_subcritical (h : Model f g α M) (hw : Dense w) (hg : 0 ≤ γ)
    (hq : 1/2 < q) (hq' : q < 1) (hs : 0 < s) (heff : 2*q-1 = s^3)
    (hp : Tendsto p atTop (𝓝 q)) (he : PriceRows f α w p E)
    (hm : LightMix w ε) (hz : γ = 0 → ε = fun n : ℕ => 1/(n:ℝ))
    (hmeas : MeasurablePower f γ ε E) :
    Tendsto (fun n => (d n)^2 * ∫ X, powerLoss γ (ε n) f X (E n X) ∂μ n)
      atTop (𝓝 ((allocation f g γ/2)*(s^2+2/s))) := by
  obtain ⟨hi,ht⟩ := h.subcritical_mean_abs hw hg hq hq' hs heff hp he hm hz hmeas
  exact mean_of_abs h.dens hi ht

/-- Raw empirical heights for every strictly positive evaluation power. -/
theorem Model.expected_subcritical_raw (h : Model f g α M) (hw : Dense w) (hg : 0 < γ)
    (hq : 1/2 < q) (hq' : q < 1) (hs : 0 < s) (heff : 2*q-1 = s^3)
    (hp : Tendsto p atTop (𝓝 q)) (he : PriceRows f α w p E)
    (hmeas : ∀ᶠ n in atTop, AEStronglyMeasurable (fun X => realized γ f X (E n X)) (μ n)) :
    Tendsto (fun n => (d n)^2 * ∫ X, realized γ f X (E n X) ∂μ n)
      atTop (𝓝 ((allocation f g γ/2)*(s^2+2/s))) := by
  simpa only [powerLoss_zero] using h.expected_subcritical hw hg.le hq hq' hs heff hp he
    (LightMix.raw w) (fun h0 => (hg.ne' h0).elim) (by simpa [MeasurablePower] using hmeas)

/-- A sample-only choice with no extra measurability or moment hypotheses. -/
theorem Model.estimator_subcritical (h : Model f g α M) (hw : Dense w) (hg : 0 ≤ γ)
    (hq : 1/2 < q) (hq' : q < 1) (hs : 0 < s) (heff : 2*q-1 = s^3)
    (hp : Tendsto p atTop (𝓝 q)) (hm : LightMix w ε)
    (hz : γ = 0 → ε = fun n : ℕ => 1/(n:ℝ)) :
    Tendsto (fun n => (d n)^2 * ∫ X, powerLoss γ (ε n) f X
      (powerEstimator α w (fun i => p i*Fast.gap w i) n X) ∂μ n)
      atTop (𝓝 ((allocation f g γ/2)*(s^2+2/s))) := by
  have hpos : ∀ᶠ n in atTop, 0 ≤ p n*Fast.gap w n := by
    filter_upwards [hp.eventually (le_mem_nhds (show 0 < q by linarith)),
      hw.gap_top.eventually (eventually_ge_atTop 0)] with n h1 h2
    exact mul_nonneg h1 h2
  have hP := powerEstimator_rows (price := fun i => p i*Fast.gap w i) h.power hw hpos
  refine h.expected_subcritical hw hg hq hq' hs heff hp ?_ hm hz ?_
  · filter_upwards [hP] with n hn
    exact ae_of_all _ hn.2
  filter_upwards [hP] with n hn
  exact (coded_power_measurable hn.1 γ (ε n) f).aestronglyMeasurable

/-- Mean integrated squared error, without smoothing. -/
theorem Model.expected_subcritical_l2 (h : Model f g α M) (hw : Dense w)
    (hq : 1/2 < q) (hq' : q < 1) (hs : 0 < s) (heff : 2*q-1 = s^3)
    (hp : Tendsto p atTop (𝓝 q)) (he : PriceRows f α w p E) (hm : MeasurableLoss f E) :
    Tendsto (fun n => (d n)^2 * ∫ X, histLoss f X (E n X) ∂μ n)
      atTop (𝓝 ((allocation f g 1/2)*(s^2+2/s))) := by
  have heq : ∀ᶠ n in atTop, (fun X => realized 1 f X (E n X)) =ᵐ[μ n]
      (fun X => histLoss f X (E n X)) := by
    filter_upwards [he] with n hn
    filter_upwards [hn] with X hx
    exact realized_one h.dens.cont hx.valid.1 X
  have hmeas : ∀ᶠ n in atTop, AEStronglyMeasurable (fun X => realized 1 f X (E n X)) (μ n) := by
    filter_upwards [heq,hm] with n hn hm'
    exact hm'.congr hn.symm
  apply (h.expected_subcritical_raw hw zero_lt_one hq hq' hs heff hp he hmeas).congr'
  filter_upwards [heq] with n hn
  exact congrArg ((d n)^2 * ·) (integral_congr_ae hn)

/-- Twice forward KL after mixing the selected histogram with mass 1/n. -/
theorem Model.expected_subcritical_smooth (h : Model f g α M) (hw : Dense w)
    (hq : 1/2 < q) (hq' : q < 1) (hs : 0 < s) (heff : 2*q-1 = s^3)
    (hp : Tendsto p atTop (𝓝 q)) (he : PriceRows f α w p E)
    (hm : ∀ᶠ n in atTop, AEStronglyMeasurable (fun X => smoothDev f X (E n X)) (μ n)) :
    Tendsto (fun n => (d n)^2 * ∫ X, smoothDev f X (E n X) ∂μ n)
      atTop (𝓝 ((allocation f g 0/2)*(s^2+2/s))) :=
  h.expected_subcritical hw (γ := 0) le_rfl hq hq' hs heff hp he hw.uniform_mix (fun _ => rfl) hm

end OracleCount.Penalised.Extreme.Fast
