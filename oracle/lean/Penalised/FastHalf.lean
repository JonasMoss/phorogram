module
public import Penalised.FastMatchingShorts
public import Penalised.FastSubRisk
import Mathlib.Tactic

/-! Risk limits below the critical price and a sharp floor above half price. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast
open Real MeasureTheory Set Filter Topology
open scoped Classical

variable {f g : ℝ → ℝ} {α γ M q s : ℝ} {w p : ℕ → ℝ} {E : Fit}
  {l : Filter (Σ n : ℕ, Fin n → ℝ)}
local notation "Λ" => Fast.gap w
local notation "d" => countScale (Fast.gap w)
local notation "μ" => iidLaw (densLaw f)

variable {ε : ℕ → ℝ}

/-- The same loss limit after a small amount of uniform smoothing. -/
theorem Model.below_limit (h : Model f g α M) (hw : Dense w) (hg : 0 ≤ γ)
    (hl : letI := h.dens.prob; l ≤ probFilter μ)
    (hq : 1/2 < q) (hq' : q < 1) (hs : 0 < s) (heff : 2*q-1 = s^3)
    (hp : Tendsto (fun z => p z.1) l (𝓝 q)) (he : PriceRows f α w p E)
    (hmix : LightMix w ε) :
    Tendsto (fun z => (d z.1)^2*powerLoss γ (ε z.1) f z.2 (E z.1 z.2)) l
      (𝓝 ((allocation f g γ/2)*(s^2+2/s))) := by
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
  have ht := (probFilter_fst μ).mono_left hl
  have hraw := h.sub_risk hw hg hl hq hq' hs heff hp he (h.matching_shorts hw hl hq hq')
  have hsmall := (hmix.small.const_mul (2*K*U*U)).comp ht
  rw [mul_zero] at hsmall
  have hlo := hraw.sub hsmall
  have hhi := hraw.add hsmall
  rw [sub_zero] at hlo
  rw [add_zero] at hhi
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_ <;>
    filter_upwards [(probFilter_ae μ he).filter_mono hl,hprob.filter_mono hl,ht.eventually hmix.valid,
      ht.eventually (hr.eventually (ge_mem_nhds (by norm_num : (0:ℝ)<1/2)))] with z hz hx hmz hrz
  all_goals
    obtain ⟨hl,hu'⟩ := abs_le.mp (power_loss_good h.dens.cont h.means h.a_pos hg hm
      h1 hm' hu hf hK hk hrz hx hz.valid hmz).1
    simp only [Function.comp_apply]
    linarith only [mul_le_mul_of_nonneg_left hl (sq_nonneg (d z.1)),
      mul_le_mul_of_nonneg_left hu' (sq_nonneg (d z.1))]

theorem Model.subcritical_limit (h : Model f g α M) (hw : Dense w) (hg : 0 ≤ γ)
    (hq : 1/2 < q) (hq' : q < 1) (hs : 0 < s) (heff : 2*q-1 = s^3)
    (hp : Tendsto p atTop (𝓝 q)) (he : PriceRows f α w p E) (hm : LightMix w ε) :
    ConvergesProb μ (fun n X => (d n)^2*powerLoss γ (ε n) f X (E n X))
      ((allocation f g γ/2)*(s^2+2/s)) := by
  have := h.dens.prob
  rw [convergesProb_iff]
  exact h.below_limit hw hg le_rfl hq hq' hs heff (hp.comp (probFilter_fst μ)) he hm

private theorem cube_price {x : ℝ} (hx : 0 < x) : ∃ u : ℝ, 0 < u ∧ x = u^3 := by
  refine ⟨x^(1/3:ℝ),by positivity,?_⟩
  rw [← rpow_mul_natCast hx.le]
  norm_num

/-- Includes arbitrary oscillating or unbounded price sequences bounded away
from half price on the upper side. -/
theorem Model.half_floor (h : Model f g α M) (hw : Dense w) (hg : 0 ≤ γ)
    {b : ℝ} (hb : 1/2 < b) (hp : ∀ᶠ n in atTop, b ≤ p n) (he : PriceRows f α w p E)
    (hm : LightMix w ε) (hpos : ∀ᶠ n in atTop, 0 < γ ∨ 0 < ε n)
    {c : ℝ} (hc : c < allocation f g γ/2) :
    letI := h.dens.prob
    ∀ᶠ z in probFilter μ, c < (d z.1)^2 * powerLoss γ (ε z.1) f z.2 (E z.1 z.2) := by
  have := h.dens.prob
  have hb' : 0 < b := by linarith
  have ht := probFilter_fst μ
  have hn := probFilter_ae μ he
  have hf : ∀ᶠ z in probFilter μ, Bias.scaledBias f γ (d z.1) (E z.1 z.2) ≤
      (d z.1)^2 * powerLoss γ (ε z.1) f z.2 (E z.1 z.2) := by
    filter_upwards [hn,ht.eventually hm.valid,ht.eventually hpos] with z hz hv hpo
    exact (h.projection_floor hg hv hpo hz.valid.1 _).2
  have ha := div_nonneg (h.allocation_nn γ) (show (0:ℝ) ≤ 2 by norm_num)
  apply eventually_of_price_limits (p := fun z => p z.1/b)
  · intro x hx
    filter_upwards [ht.eventually hp] with z hz
    exact hx.trans_le ((one_le_div hb').mpr hz)
  · intro l hl u hu hlim
    let q := u^3*b
    have hq : 1/2 < q := hb.trans_le (le_mul_of_one_le_left hb'.le (one_le_pow₀ hu))
    have hprice : Tendsto (fun z => p z.1) l (𝓝 q) := by
      simpa only [div_mul_cancel₀ _ hb'.ne'] using hlim.mul_const b
    rcases lt_or_ge q 1 with hq'|hq'
    · obtain ⟨s,hs,heff⟩ := cube_price (show 0 < 2*q-1 by linarith)
      exact (h.below_limit hw hg hl hq hq' hs heff hprice he hm).eventually
        (lt_mem_nhds (hc.trans_le (le_mul_of_one_le_right ha
          (le_trans (by norm_num : (1:ℝ) ≤ 3) (subcritical_factor hs)))))
    obtain ⟨s,hs,heff⟩ := cube_price (show 0 < q by linarith)
    have hs' : 1 ≤ s := by
      by_contra! hlt
      linarith [pow_lt_one₀ hs.le hlt (by decide : 3 ≠ 0)]
    rw [heff] at hprice
    have hgt := (h.bias_fixed hw hg hl hs' hprice he).eventually
      (lt_mem_nhds (hc.trans_le (le_mul_of_one_le_left ha (one_le_pow₀ hs'))))
    exact (hgt.and (hf.filter_mono hl)).mono fun _ hz => hz.1.trans_le hz.2
  intro l hl hlim
  have hprice : Tendsto (fun z => p z.1) l atTop := by
    simpa only [div_mul_cancel₀ _ hb'.ne'] using hlim.atTop_mul_const hb'
  have hnear := hn.filter_mono hl
  have hgt := h.escape_floor hg (hw.scales.count_top.comp (ht.mono_left hl))
    (hnear.mono fun _ hz => hz.valid.1) (h.overprice hw hl hprice hnear) hc
  exact (hgt.and (hf.filter_mono hl)).mono fun _ hz => hz.1.trans_le hz.2

private theorem expected_of_floor (h : Model f g α M) (hg : 0 ≤ γ)
    (he : PriceRows f α w p E) (hm : LightMix w ε)
    (hpos : ∀ᶠ n in atTop, 0 < γ ∨ 0 < ε n)
    (hi : ∀ᶠ n in atTop, Integrable (fun X => powerLoss γ (ε n) f X (E n X)) (μ n))
    {c y : ℝ} (hy : c < y)
    (ha : letI := h.dens.prob
          ∀ᶠ z in probFilter μ, y < (d z.1)^2*powerLoss γ (ε z.1) f z.2 (E z.1 z.2)) :
    ∀ᶠ n in atTop, c < (d n)^2 * ∫ X, powerLoss γ (ε n) f X (E n X) ∂μ n := by
  have := h.dens.prob
  let A := fun n => {X | ¬ y < (d n)^2 * powerLoss γ (ε n) f X (E n X)}
  change Tendsto (fun n => (μ n).real (A n)) atTop (𝓝 0) at ha
  have hl := (tendsto_const_nhds (x := y)).sub (ha.mul_const y)
  rw [zero_mul,sub_zero] at hl
  filter_upwards [hl.eventually (lt_mem_nhds hy),he,hm.valid,hpos,hi] with n hn hv hm' hp hi'
  let S := toMeasurable (μ n) (A n)
  have hs : MeasurableSet S := measurableSet_toMeasurable _ _
  rw [← integral_const_mul]
  refine lt_of_lt_of_le (b := ∫ X, y - S.indicator (fun _ => y) X ∂μ n) ?_ ?_
  · rw [integral_sub (integrable_const _) ((integrable_const _).indicator hs),
      integral_indicator_const _ hs,integral_const,probReal_univ,one_smul,smul_eq_mul]
    simpa [S,Measure.real] using hn
  apply integral_mono_ae ((integrable_const _).sub ((integrable_const _).indicator hs))
    (hi'.const_mul _)
  filter_upwards [hv] with X hX
  simp only [Pi.sub_apply]
  by_cases hx : X ∈ S
  · rw [indicator_of_mem hx,sub_self]
    exact mul_nonneg (sq_nonneg _) (h.projection_floor hg hm' hp (X := X) hX.valid.1 (d n)).1
  rw [indicator_of_notMem hx,sub_zero]
  exact le_of_not_gt fun hgt => hx (subset_toMeasurable (μ n) (A n) (not_lt.mpr hgt.le))

theorem Model.expected_half_floor (h : Model f g α M) (hw : Dense w) (hg : 0 ≤ γ)
    {b : ℝ} (hb : 1/2 < b) (hp : ∀ᶠ n in atTop, b ≤ p n) (he : PriceRows f α w p E)
    (hm : LightMix w ε) (hpos : ∀ᶠ n in atTop, 0 < γ ∨ 0 < ε n)
    (hi : ∀ᶠ n in atTop, Integrable (fun X => powerLoss γ (ε n) f X (E n X)) (μ n))
    {c : ℝ} (hc : c < allocation f g γ/2) :
    ∀ᶠ n in atTop, c < (d n)^2 * ∫ X, powerLoss γ (ε n) f X (E n X) ∂μ n := by
  obtain ⟨y,hy,hy'⟩ := exists_between hc
  exact expected_of_floor h hg he hm hpos hi hy (h.half_floor hw hg hb hp he hm hpos hy')

theorem Model.expected_subcritical_floor (h : Model f g α M) (hw : Dense w) (hg : 0 ≤ γ)
    (hq : 1/2 < q) (hq' : q < 1) (hs : 0 < s) (heff : 2*q-1 = s^3)
    (hp : Tendsto p atTop (𝓝 q)) (he : PriceRows f α w p E)
    (hm : LightMix w ε) (hpos : ∀ᶠ n in atTop, 0 < γ ∨ 0 < ε n)
    (hi : ∀ᶠ n in atTop, Integrable (fun X => powerLoss γ (ε n) f X (E n X)) (μ n))
    {c : ℝ} (hc : c < (allocation f g γ/2)*(s^2+2/s)) :
    ∀ᶠ n in atTop, c < (d n)^2 * ∫ X, powerLoss γ (ε n) f X (E n X) ∂μ n := by
  have := h.dens.prob
  obtain ⟨y,hy,hy'⟩ := exists_between hc
  exact expected_of_floor h hg he hm hpos hi hy
    ((h.below_limit hw hg le_rfl hq hq' hs heff (hp.comp (probFilter_fst μ)) he hm).eventually
      (lt_mem_nhds hy'))

end OracleCount.Penalised.Extreme.Fast
