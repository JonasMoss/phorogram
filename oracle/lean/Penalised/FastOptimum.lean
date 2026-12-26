module
public import Penalised.FastUniversal
import Mathlib.Tactic

/-! Sharp attainable lower bound for arbitrary deterministic penalty sequences. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast
open Real MeasureTheory Set Filter Topology
open scoped Classical

variable {f g : ℝ → ℝ} {α γ M : ℝ} {w p ε : ℕ → ℝ} {E : Fit}
local notation "Λ" => Fast.gap w
local notation "d" => countScale (Fast.gap w)
local notation "μ" => iidLaw (densLaw f)

def sqrtMargin (w : ℕ → ℝ) (n : ℕ) := √(Bias.draftRate w n)

theorem Dense.sqrt_margin (hw : Dense w) : Margin w (sqrtMargin w) := by
  have ht : Tendsto (sqrtMargin w) atTop (𝓝 0) := by
    unfold sqrtMargin
    simpa only [sqrt_zero] using hw.draft_zero.sqrt
  refine ⟨?_,ht,?_⟩
  · filter_upwards [hw.gap_top.eventually (eventually_gt_atTop 1)] with n hn
    have := log_pos hn
    have := zero_lt_one.trans hn
    unfold sqrtMargin Bias.draftRate relativeRate
    positivity
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [ht.eventually (ge_mem_nhds hc)] with n hn
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (draft_nn w n),
    abs_of_nonneg (show 0 ≤ sqrtMargin w n from sqrt_nonneg _)]
  exact (sq_sqrt (draft_nn w n)).symm.le.trans (by
    rw [sq]
    exact mul_le_mul_of_nonneg_right hn (sqrt_nonneg _))

theorem Model.price_integrable (h : Model f g α M) (hw : Dense w) (hg : 0 ≤ γ)
    (he : PriceRows f α w p E) (hm : LightMix w ε)
    (hz : γ = 0 → ε = fun n : ℕ => 1/(n:ℝ)) (hmeas : MeasurablePower f γ ε E) :
    ∀ᶠ n in atTop, Integrable (fun X => powerLoss γ (ε n) f X (E n X)) (μ n) := by
  have := h.dens.prob
  obtain ⟨k,hk⟩ := exists_nat_gt γ
  obtain ⟨m,U,_,h1,_,_,hf⟩ := power_range h.dens.cont h.regular.pos h.a_pos h.A
  filter_upwards [he,hm.valid,hmeas,eventually_ge_atTop 2,
    hw.scales.mass_top.eventually (eventually_ge_atTop 1),
    hw.gap_top.eventually (eventually_ge_atTop 1),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop U)]
    with n hn hv hi hn' hu hl hnU
  have hw' := hl.trans ((one_le_div (zero_lt_one.trans_le hl)).mp hu)
  rcases hg.eq_or_lt with h0|hg'
  · subst γ
    have hh := hz rfl
    subst ε
    apply (integrable_const ((2*(∫ t in (0:ℝ)..1, f t^2)+2)*n)).mono' hi
    filter_upwards [hn] with X hX
    obtain ⟨hl,hu⟩ := smooth_crude h.dens h.regular.pos hn' hw' (X := X) hX.valid
    change ‖smoothDev f X (E n X)‖ ≤ _
    rwa [Real.norm_of_nonneg hl]
  apply (integrable_const ((2/(γ*(1+γ))*(1+γ))*(n:ℝ)^(k+1))).mono' hi
  filter_upwards [hn] with X hX
  obtain ⟨hl,hu⟩ := power_loss_crude h.dens.cont hg' h.regular.pos
    (fun t ht => (hf t ht).2.trans hnU) (h1.2.trans hnU) hw' hv (X := X) hX.valid hk.le
  rwa [Real.norm_of_nonneg hl]

/-- For a fixed fitting power and minimum-width sequence, the estimator
using the explicit square-root margin attains the bound. -/
theorem Model.sqrt_attains (h : Model f g α M) (hw : Dense w) (hg : 0 ≤ γ) :
    Tendsto (fun n => (d n)^2 *
      ∫ X, powerLoss γ (1/n) f X (marginEstimator α w (sqrtMargin w) n X) ∂μ n)
      atTop (𝓝 (allocation f g γ/2)) :=
  h.estimator_uniform_power hg hw hw.sqrt_margin

/-- All common lower bounds for scaled expected loss, stated using eventual
inequalities to include sequences with infinite lower limit. -/
def commonFloors (f : ℝ → ℝ) (α γ : ℝ) (w : ℕ → ℝ) : Set ℝ :=
  {A | ∀ (p : ℕ → ℝ) (E : Fit) (ε : ℕ → ℝ), (∀ᶠ n in atTop, 0 ≤ p n) →
    PriceRows f α w p E → LightMix w ε → (γ = 0 → ε = fun n : ℕ => 1/(n:ℝ)) →
    MeasurablePower f γ ε E → ∀ c < A, ∀ᶠ n in atTop,
      c < (countScale (Fast.gap w) n)^2 *
        ∫ X, powerLoss γ (ε n) f X (E n X) ∂iidLaw (densLaw f) n}

theorem Model.sharp_floor (h : Model f g α M) (hw : Dense w) (hg : 0 ≤ γ) :
    IsGreatest (commonFloors f α γ w) (allocation f g γ/2) := by
  constructor
  · intro p E ε hp he hm hz hmeas c hc
    have hpos : ∀ᶠ n in atTop, 0 < γ ∨ 0 < ε n := by
      filter_upwards [eventually_gt_atTop 0] with n hn
      rcases hg.eq_or_lt with h0|h0
      · right
        rw [hz h0.symm]
        positivity
      exact Or.inl h0
    exact h.expected_universal_floor hw hg hp he hm hpos
      (h.price_integrable hw hg he hm hz hmeas) hc
  intro A hA
  by_contra! hlt
  obtain ⟨c,hc,hc'⟩ := exists_between hlt
  let b := sqrtMargin w
  let P := marginEstimator α w b
  have hpos : ∀ᶠ n in atTop, 0 ≤ 1+b n := by
    filter_upwards [hw.sqrt_margin.pos] with n hn
    exact add_nonneg zero_le_one hn.le
  have hm : MeasurablePower f γ (fun n => 1/(n:ℝ)) P := by
    filter_upwards [marginEstimator_spec h.power hw hw.sqrt_margin] with n hn
    exact (coded_power_measurable hn.1 γ (1/n) f).aestronglyMeasurable
  have hgt := hA (fun n => 1+b n) P _ hpos
    (marginEstimator_fitted f h.power hw hw.sqrt_margin) hw.uniform_mix (fun _ => rfl) hm c hc'
  obtain ⟨n,hn,hn'⟩ := (hgt.and ((h.sqrt_attains hw hg).eventually (gt_mem_nhds hc))).exists
  exact hn.not_ge hn'.le

/-- The unpenalised empirical estimator, including pure L² fitting,
has diverging scaled expected loss under uniform smoothing. -/
theorem Model.zero_price (h : Model f g α M) (hw : Dense w) (hg : 0 ≤ γ) :
    Tendsto (fun n => (d n)^2 *
      ∫ X, powerLoss γ (1/n) f X (powerEstimator α w (fun _ => 0) n X) ∂μ n)
      atTop atTop := by
  let P := powerEstimator α w (fun _ => 0)
  have hp : ∀ᶠ n : ℕ in atTop, (0:ℝ) ≤ (fun _ : ℕ => (0:ℝ)) n := Eventually.of_forall fun _ => le_rfl
  have hP := powerEstimator_rows (price := fun _ => 0) h.power hw hp
  have he : PriceRows f α w (fun _ => 0) P := by
    filter_upwards [hP] with n hn
    simp only [zero_mul]
    exact ae_of_all _ hn.2
  have hm : MeasurablePower f γ (fun n => 1/(n:ℝ)) P := by
    filter_upwards [hP] with n hn
    exact (coded_power_measurable hn.1 γ (1/n) f).aestronglyMeasurable
  refine h.expected_escape hw hg (p := fun _ => 0) hp (fun r hr =>
    Eventually.of_forall fun _ => by linarith) he hw.uniform_mix ?_
    (h.price_integrable hw hg he hw.uniform_mix (fun _ => rfl) hm)
  filter_upwards [eventually_gt_atTop 0] with n hn
  right
  positivity

/-- For positive evaluation powers no smoothing or separate integrability
assumption is needed, even when the limiting price ratio is exactly half. -/
theorem Model.raw_escape (h : Model f g α M) (hw : Dense w) (hg : 0 < γ)
    (hp : ∀ᶠ n in atTop, 0 ≤ p n) (hlo : ∀ r : ℝ, 1/2 < r → ∀ᶠ n in atTop, p n ≤ r)
    (he : PriceRows f α w p E)
    (hm : ∀ᶠ n in atTop, AEStronglyMeasurable (fun X => realized γ f X (E n X)) (μ n)) :
    Tendsto (fun n => (d n)^2 * ∫ X, realized γ f X (E n X) ∂μ n) atTop atTop := by
  have hi := h.price_integrable hw hg.le he (LightMix.raw w) (fun heq => (hg.ne' heq).elim)
    (by simpa [MeasurablePower] using hm)
  simpa only [powerLoss_zero] using h.expected_escape hw hg.le hp hlo he (LightMix.raw w)
    (Eventually.of_forall fun _ => Or.inl hg) hi

/-- Formulation in terms of the actual price passed to the estimator. -/
theorem Model.estimator_floor (h : Model f g α M) (hw : Dense w) (hg : 0 ≤ γ)
    {price : ℕ → ℝ} (hp : ∀ᶠ n in atTop, 0 ≤ price n)
    {c : ℝ} (hc : c < allocation f g γ/2) :
    ∀ᶠ n in atTop, c < (d n)^2 *
      ∫ X, powerLoss γ (1/n) f X (powerEstimator α w price n X) ∂μ n := by
  let p := fun n => price n / Λ n
  have hP := powerEstimator_rows h.power hw hp
  have hl := hw.gap_top.eventually (eventually_gt_atTop 0)
  have hnn : ∀ᶠ n in atTop, 0 ≤ p n := by
    filter_upwards [hp,hl] with n hn hn'
    exact div_nonneg hn hn'.le
  have he : PriceRows f α w p (powerEstimator α w price) := by
    filter_upwards [hP,hl] with n hn hn'
    simp only [p,div_mul_cancel₀ _ hn'.ne']
    exact ae_of_all _ hn.2
  refine h.sharp_floor hw hg |>.1 p _ _ hnn he hw.uniform_mix (fun _ => rfl) ?_ c hc
  filter_upwards [hP] with n hn
  exact (coded_power_measurable hn.1 γ (1/n) f).aestronglyMeasurable

end OracleCount.Penalised.Extreme.Fast
