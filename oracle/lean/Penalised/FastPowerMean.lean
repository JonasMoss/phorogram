module
public import Penalised.FastPowerLoss
public import Penalised.FastSmoothMean
import Mathlib.Tactic

/-! Sharp mean absolute limits at arbitrary fixed positive evaluation powers. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast
open Real MeasureTheory Set Filter Topology
open scoped Classical

variable {f g : ℝ → ℝ} {α γ M : ℝ} {w b ε : ℕ → ℝ} {E : Fit}
local notation "Λ" => Fast.gap w
local notation "δ" => countScale (Fast.gap w)
local notation "μ" => iidLaw (densLaw f)

/-- Pay for the original exceptional set in the integrable remainder, leaving
the new exceptional set free to have an arbitrarily high polynomial exponent. -/
theorem Model.band_integrable_envelope {p : ℕ → ℝ} (h : Model f g α M) (hw : Dense w) (hb : PriceBand p)
    (he : PriceRows f α w p E) :
    ∃ W C : ℝ, 0 < W ∧ 0 < C ∧ ∀ᶠ n in atTop,
      ∃ R : (Fin n → ℝ) → ℝ, (∀ X, 0 ≤ R X) ∧ Integrable R (μ n) ∧
        (∫ X, R X ∂μ n) ≤ C/Λ n ∧
        ∀ᵐ X ∂μ n, (δ n)^2*histLoss f X (E n X) ≤ W+R X := by
  have := h.dens.prob
  obtain ⟨W,B,C,hW,hB,hC,hbnd⟩ := h.band_envelope hw hb he
  let J := 2*(∫ x in (0:ℝ)..1, f x^2)+2
  have hJ : 0 < J := by
    have h0 : 0 ≤ ∫ x in (0:ℝ)..1, f x^2 :=
      intervalIntegral.integral_nonneg_of_forall zero_le_one (fun _ => sq_nonneg _)
    unfold J
    positivity
  refine ⟨W,C+B*J,hW,by positivity,?_⟩
  filter_upwards [hbnd,he,eventually_ge_atTop 1,hw.gap_top.eventually (eventually_ge_atTop 1),
    hw.scales.mass_top.eventually (eventually_ge_atTop 1),
    hw.scales.count_top.eventually (eventually_ge_atTop 1)] with n hn hfit hn' hl hu hd
  obtain ⟨R,A,hR,hi,hmean,hA,hgood⟩ := hn
  let S := toMeasurable (μ n) A
  let H := (δ n)^2*(J*n)
  have hH : 0 ≤ H := by unfold H; positivity
  have hs : MeasurableSet S := measurableSet_toMeasurable _ _
  have hj : Integrable (S.indicator fun _ => H) (μ n) := (integrable_const _).indicator hs
  refine ⟨fun X => R X + S.indicator (fun _ => H) X,
    fun X => add_nonneg (hR X) (indicator_nonneg (fun _ _ => hH) _),hi.add hj,?_,?_⟩
  · rw [integral_add hi hj,integral_indicator_const _ hs,smul_eq_mul,add_div]
    apply add_le_add hmean
    have hS : (μ n).real S = (μ n).real A := by simp [S,Measure.real]
    rw [hS]
    refine (mul_le_mul_of_nonneg_right hA hH).trans ?_
    have hd' := zero_lt_one.trans_le hd
    have hl' := zero_lt_one.trans_le hl
    unfold H
    rw [scale_identity n hl']
    field_simp
    exact hd
  filter_upwards [hfit,hgood,h.dens.reg n] with X hx hy hz
  by_cases hX : X ∈ S
  · rw [indicator_of_mem hX]
    have hle := crude_loss h.dens.cont hn' (hl.trans ((one_le_div
      (zero_lt_one.trans_le hl)).mp hu)) hz.mem hx.valid
    refine (mul_le_mul_of_nonneg_left hle (sq_nonneg (δ n))).trans ?_
    change H ≤ W + (R X + H)
    linarith [hR X]
  rw [indicator_of_notMem hX,add_zero]
  exact hy fun h' => hX (subset_toMeasurable (μ n) A h')

theorem Model.integrable_envelope (h : Model f g α M) (hw : Dense w) (hb : Margin w b)
    (he : FittedRows f α w b E) :
    ∃ W C : ℝ, 0 < W ∧ 0 < C ∧ ∀ᶠ n in atTop,
      ∃ R : (Fin n → ℝ) → ℝ, (∀ X, 0 ≤ R X) ∧ Integrable R (μ n) ∧
        (∫ X, R X ∂μ n) ≤ C/Λ n ∧
        ∀ᵐ X ∂μ n, (δ n)^2*histLoss f X (E n X) ≤ W+R X := by
  exact h.band_integrable_envelope hw hb.band he

structure LightMix (w ε : ℕ → ℝ) : Prop where
  valid : ∀ᶠ n in atTop, ε n ∈ Icc (0:ℝ) 1
  small : Tendsto (fun n => (countScale (Fast.gap w) n)^2 * ε n) atTop (𝓝 0)

theorem LightMix.raw (w : ℕ → ℝ) : LightMix w (fun _ => 0) :=
  ⟨Eventually.of_forall fun _ => ⟨le_rfl,zero_le_one⟩,by simp⟩

theorem Dense.uniform_mix (hw : Dense w) : LightMix w (fun n => 1/(n:ℝ)) := by
  constructor
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
    exact ⟨by positivity,(div_le_one (zero_lt_one.trans_le hn')).mpr hn'⟩
  have ht : Tendsto (fun n => 1/(δ n*Λ n)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (hw.scales.count_top.atTop_mul_atTop₀ hw.gap_top)
  apply ht.congr'
  filter_upwards [hw.gap_top.eventually (eventually_gt_atTop 0),
    hw.scales.count_top.eventually (eventually_gt_atTop 0)] with n hl hd
  rw [scale_identity n hl]
  field_simp

theorem Model.power_prob (h : Model f g α M) (hg : 0 ≤ γ) (hw : Dense w)
    (hb : Margin w b) (he : FittedRows f α w b E) (hmix : LightMix w ε) :
    ConvergesProb μ (fun n X => (δ n)^2*powerLoss γ (ε n) f X (E n X))
      (allocation f g γ/2) := by
  have := h.dens.prob
  obtain ⟨m,U,hm,h1,hm',hu,hf⟩ := power_range h.dens.cont h.regular.pos h.a_pos h.A
  obtain ⟨K,hK,hk⟩ := curvature_cap hm (h1.1.trans h1.2) γ
  obtain ⟨C,B,_,_,hrel⟩ := hw.relative h.dens h.means h.a_pos h.A_pos
  have hprob : ∀ᶠ z in probFilter μ, Relative f z.2 (w z.1) (C*relativeRate w z.1) := by
    change Tendsto (fun n => (μ n).real {X | ¬ Relative f X (w n) (C*relativeRate w n)})
      atTop (𝓝 0)
    exact squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) hrel
      (tendsto_const_nhds.div_atTop
        ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp (tendsto_natCast_atTop_atTop (R := ℝ))))
  have hr : Tendsto (fun n => C*relativeRate w n) atTop (𝓝 0) := by
    simpa using hw.relative_zero.const_mul C
  have ht := probFilter_fst μ
  have hraw := h.cross_power hg hw hb he
  rw [convergesProb_iff] at hraw ⊢
  have hsmall := (hmix.small.const_mul (2*K*U*U)).comp ht
  rw [mul_zero] at hsmall
  have hlo := hraw.sub hsmall
  have hhi := hraw.add hsmall
  rw [sub_zero] at hlo
  rw [add_zero] at hhi
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_ <;>
    filter_upwards [probFilter_ae μ he,hprob,ht.eventually hmix.valid,
      ht.eventually (hr.eventually (ge_mem_nhds (by norm_num : (0:ℝ)<1/2)))] with z hz hx hmz hrz
  all_goals
    obtain ⟨hl,hu'⟩ := abs_le.mp (power_loss_good h.dens.cont h.means h.a_pos hg hm
      h1 hm' hu hf hK hk hrz hx hz.valid hmz).1
    simp only [Function.comp_apply]
    linarith only [mul_le_mul_of_nonneg_left hl (sq_nonneg (δ z.1)),
      mul_le_mul_of_nonneg_left hu' (sq_nonneg (δ z.1))]

/-- The measurability assumption concerns only the scalar loss. -/
def MeasurablePower (f : ℝ → ℝ) (γ : ℝ) (ε : ℕ → ℝ) (E : Fit) :=
  ∀ᶠ n in atTop, AEStronglyMeasurable (fun X => powerLoss γ (ε n) f X (E n X))
    (iidLaw (densLaw f) n)

theorem Model.band_power_mean_abs {p : ℕ → ℝ} {t : ℝ} (h : Model f g α M) (hg : 0 < γ) (hw : Dense w)
    (hb : PriceBand p) (he : PriceRows f α w p E) (hmix : LightMix w ε)
    (hprob : ConvergesProb μ (fun n X => (δ n)^2*powerLoss γ (ε n) f X (E n X)) t)
    (hmeas : MeasurablePower f γ ε E) :
    (∀ᶠ n in atTop, Integrable (fun X => powerLoss γ (ε n) f X (E n X)) (μ n)) ∧
    Tendsto (fun n => ∫ X, |(δ n)^2*powerLoss γ (ε n) f X (E n X)-t| ∂μ n)
      atTop (𝓝 0) := by
  have := h.dens.prob
  obtain ⟨k,hk'⟩ := exists_nat_gt γ
  obtain ⟨W,C,hW,hC,hbnd⟩ := h.band_integrable_envelope hw hb he
  obtain ⟨c,B,_,hB,hrel⟩ := hw.relative_poly k h.dens h.means h.a_pos h.A_pos
  obtain ⟨m,U,hm,h1,hm',hu,hf⟩ := power_range h.dens.cont h.regular.pos h.a_pos h.A
  obtain ⟨K,hK,hk⟩ := curvature_cap hm (h1.1.trans h1.2) γ
  apply mean_abs_poly k h.dens hw hmeas hprob
    (show 0 < 2/(γ*(1+γ))*(1+γ) by positivity) (show 0 < K*W+1 by positivity) hB
    (show 0 < K*C by positivity)
  · filter_upwards [hw.scales.mass_top.eventually (eventually_ge_atTop 1),
      hw.gap_top.eventually (eventually_ge_atTop 1),he,hmix.valid,
      (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop U)]
      with n hn hl hfit hε hn'
    have hw' := hl.trans ((one_le_div (zero_lt_one.trans_le hl)).mp hn)
    filter_upwards [hfit] with X hx
    exact power_loss_crude h.dens.cont hg h.regular.pos (fun t ht => (hf t ht).2.trans hn')
      (h1.2.trans hn') hw' hε hx.valid hk'.le
  have hr : Tendsto (fun n => c*relativeRate w n) atTop (𝓝 0) := by
    simpa using hw.relative_zero.const_mul c
  have hs := hmix.small.const_mul (2*K*U*U)
  rw [mul_zero] at hs
  filter_upwards [hbnd,hrel,he,hmix.valid,hr.eventually (ge_mem_nhds
    (by norm_num : (0:ℝ)<1/2)),hs.eventually (ge_mem_nhds zero_lt_one)]
    with n hbd hrel hfit hε hr' hs'
  obtain ⟨R,hR,hi,hmean,hgood⟩ := hbd
  refine ⟨fun X => K*R X,{X | ¬ Relative f X (w n) (c*relativeRate w n)},
    fun X => mul_nonneg hK.le (hR X),hi.const_mul _,?_,hrel,?_⟩
  · rw [integral_const_mul,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hmean hK.le
  filter_upwards [hgood,hfit] with X hx hD hz
  obtain ⟨hdev,hraw⟩ := power_loss_good h.dens.cont h.means h.a_pos hg.le hm h1 hm' hu hf
    hK hk hr' (not_not.mp hz) hD.valid hε
  linarith only [mul_le_mul_of_nonneg_left (abs_le.mp hdev).2 (sq_nonneg (δ n)),
    mul_le_mul_of_nonneg_left hraw (sq_nonneg (δ n)),hs',mul_le_mul_of_nonneg_left hx hK.le]

theorem Model.power_mean_abs (h : Model f g α M) (hg : 0 < γ) (hw : Dense w)
    (hb : Margin w b) (he : FittedRows f α w b E) (hmix : LightMix w ε)
    (hmeas : MeasurablePower f γ ε E) :
    (∀ᶠ n in atTop, Integrable (fun X => powerLoss γ (ε n) f X (E n X)) (μ n)) ∧
    Tendsto (fun n => ∫ X, |(δ n)^2*powerLoss γ (ε n) f X (E n X)-allocation f g γ/2| ∂μ n)
      atTop (𝓝 0) := by
  exact h.band_power_mean_abs hg hw hb.band he hmix (h.power_prob hg.le hw hb he hmix) hmeas

theorem mean_of_abs (hf : Dens f g) {Y : ∀ n : ℕ, (Fin n → ℝ) → ℝ} {c : ℝ}
    (hi : ∀ᶠ n in atTop, Integrable (Y n) (μ n))
    (ht : Tendsto (fun n => ∫ X, |(δ n)^2*Y n X-c| ∂μ n) atTop (𝓝 0)) :
    Tendsto (fun n => (δ n)^2 * ∫ X, Y n X ∂μ n) atTop (𝓝 c) := by
  have := hf.prob
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ ht
  filter_upwards [hi] with n hn
  rw [Real.dist_eq,← integral_const_mul]
  refine le_trans (le_of_eq ?_) (abs_integral_le_integral_abs
    (f := fun X => (δ n)^2*Y n X-c))
  rw [integral_sub (hn.const_mul _) (integrable_const _),integral_const,probReal_univ,one_smul]

/-- No smoothing is needed at any strictly positive evaluation power. -/
theorem Model.expected_power (h : Model f g α M) (hg : 0 < γ) (hw : Dense w)
    (hb : Margin w b) (he : FittedRows f α w b E)
    (hmeas : ∀ᶠ n in atTop, AEStronglyMeasurable (fun X => realized γ f X (E n X)) (μ n)) :
    Tendsto (fun n => (δ n)^2 * ∫ X, realized γ f X (E n X) ∂μ n)
      atTop (𝓝 (allocation f g γ/2)) := by
  have hm := h.power_mean_abs hg hw hb he (LightMix.raw w)
    (by simpa [MeasurablePower] using hmeas)
  simp only [powerLoss_zero] at hm
  exact mean_of_abs h.dens hm.1 hm.2

/-- One uniformly smoothed histogram works at all fixed powers, including
the normalized zero-power loss (twice forward KL). -/
theorem Model.uniform_mean_abs (h : Model f g α M) (hg : 0 ≤ γ) (hw : Dense w)
    (hb : Margin w b) (he : FittedRows f α w b E)
    (hmeas : MeasurablePower f γ (fun n => 1/(n:ℝ)) E) :
    (∀ᶠ n : ℕ in atTop, Integrable (fun X => powerLoss γ (1/n) f X (E n X)) (μ n)) ∧
    Tendsto (fun n => ∫ X, |(δ n)^2*powerLoss γ (1/n) f X (E n X)-allocation f g γ/2| ∂μ n)
      atTop (𝓝 0) := by
  rcases hg.eq_or_lt with h0|hpos
  · subst γ
    exact h.smooth_mean_abs hw hb he hmeas
  exact h.power_mean_abs hpos hw hb he hw.uniform_mix hmeas

theorem Model.expected_uniform_power (h : Model f g α M) (hg : 0 ≤ γ) (hw : Dense w)
    (hb : Margin w b) (he : FittedRows f α w b E)
    (hmeas : MeasurablePower f γ (fun n => 1/(n:ℝ)) E) :
    Tendsto (fun n => (δ n)^2 * ∫ X, powerLoss γ (1/n) f X (E n X) ∂μ n)
      atTop (𝓝 (allocation f g γ/2)) := by
  obtain ⟨hi,ht⟩ := h.uniform_mean_abs hg hw hb he hmeas
  exact mean_of_abs h.dens hi ht

end OracleCount.Penalised.Extreme.Fast
