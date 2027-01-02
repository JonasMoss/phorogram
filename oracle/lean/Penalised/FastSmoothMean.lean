module
public import Penalised.FastSmooth
import Mathlib.Tactic

/-! Sharp mean absolute convergence for the uniformly smoothed histogram. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast
open Real MeasureTheory Set Filter Topology
open scoped Classical

variable {f g : ℝ → ℝ} {γ M : ℝ} {w b : ℕ → ℝ} {E : Fit}
local notation "Λ" => Fast.gap w
local notation "δ" => countScale (Fast.gap w)
local notation "μ" => iidLaw (densLaw f)

private theorem smooth_rate (hw : Dense w) :
    Tendsto (fun n => (δ n)^2*(6/n)) atTop (𝓝 0) := by
  have ht : Tendsto (fun n => 6/(δ n*Λ n)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (hw.scales.count_top.atTop_mul_atTop₀ hw.gap_top)
  apply ht.congr'
  filter_upwards [hw.gap_top.eventually (eventually_gt_atTop 0),
    hw.scales.count_top.eventually (eventually_gt_atTop 0)] with n hl hd
  rw [scale_identity n hl]
  field_simp

theorem Model.smooth_prob (h : Model f g γ M) (hw : Dense w) (hb : Margin w b)
    (he : FittedRows f γ w b E) :
    ConvergesProb μ (fun n X => (δ n)^2*smoothDev f X (E n X)) (allocation f g 0/2) := by
  have := h.dens.prob
  have ht := probFilter_fst μ
  have hlo := (h.transfer_prob le_rfl hw hb he).1
  have hup := h.cross_power le_rfl hw hb he
  rw [convergesProb_iff] at hlo hup ⊢
  have hlim := hup.add ((smooth_rate hw).comp ht)
  rw [add_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hlim ?_ ?_
  · filter_upwards [probFilter_ae μ he,ht.eventually (eventually_ge_atTop 2)] with z hz hn
    exact smooth_lower h.dens h.means h.a_pos hn hz.valid.1 _
  obtain ⟨C,B,_,_,hrel⟩ := hw.relative h.dens h.means h.a_pos h.A_pos
  have hprob : ∀ᶠ z in probFilter μ, Relative f z.2 (w z.1) (C*relativeRate w z.1) := by
    change Tendsto (fun n => (μ n).real {X | ¬ Relative f X (w n) (C*relativeRate w n)})
      atTop (𝓝 0)
    exact squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) hrel
      (tendsto_const_nhds.div_atTop
        ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp (tendsto_natCast_atTop_atTop (R := ℝ))))
  have hr : Tendsto (fun n => C*relativeRate w n) atTop (𝓝 0) := by
    simpa using hw.relative_zero.const_mul C
  filter_upwards [probFilter_ae μ he,ht.eventually (eventually_ge_atTop 2),hprob,
    ht.eventually (hr.eventually (ge_mem_nhds (by norm_num : (0:ℝ)<1/2)))] with z hz hn hx hr'
  have hh := (smooth_good h.dens h.means h.a_pos h.regular.pos hn hr' hx hz.valid).1
  simpa only [mul_add,Function.comp_apply] using mul_le_mul_of_nonneg_left hh (sq_nonneg (δ z.1))

theorem Model.band_smooth_mean_abs {p : ℕ → ℝ} {t : ℝ} (h : Model f g γ M) (hw : Dense w) (hb : PriceBand p)
    (he : PriceRows f γ w p E)
    (hprob : ConvergesProb μ (fun n X => (δ n)^2*smoothDev f X (E n X)) t)
    (hm : ∀ᶠ n in atTop, AEStronglyMeasurable (fun X => smoothDev f X (E n X)) (μ n)) :
    (∀ᶠ n in atTop, Integrable (fun X => smoothDev f X (E n X)) (μ n)) ∧
    Tendsto (fun n => ∫ X, |(δ n)^2*smoothDev f X (E n X) - t| ∂μ n)
      atTop (𝓝 0) := by
  have := h.dens.prob
  obtain ⟨W,B,C,hW,hB,hC,hbnd⟩ := h.band_envelope hw hb he
  obtain ⟨c,F,_,hF,hrel⟩ := hw.relative h.dens h.means h.a_pos h.A_pos
  let J := 2*(∫ x in (0:ℝ)..1, f x^2)+2
  have hJ : 0 < J := by
    have h0 : 0 ≤ ∫ x in (0:ℝ)..1, f x^2 :=
      intervalIntegral.integral_nonneg_of_forall zero_le_one (fun _ => sq_nonneg _)
    unfold J
    positivity
  have ha := h.a_pos
  apply mean_abs_of_envelope h.dens hw hm hprob hJ
    (show 0 < 4/h.a*W+1 by positivity) (show 0 < B+F by positivity)
    (show 0 < 4/h.a*C by positivity)
  · filter_upwards [hw.scales.mass_top.eventually (eventually_ge_atTop 1),
      hw.gap_top.eventually (eventually_ge_atTop 1),he,eventually_ge_atTop 2] with n hn hl hfit hn'
    have hu := hl.trans ((one_le_div (zero_lt_one.trans_le hl)).mp hn)
    filter_upwards [hfit] with X hx
    exact smooth_crude h.dens h.regular.pos hn' hu hx.valid
  have hr : Tendsto (fun n => c*relativeRate w n) atTop (𝓝 0) := by
    simpa using hw.relative_zero.const_mul c
  filter_upwards [hbnd,hrel,he,eventually_ge_atTop 2,
    hr.eventually (ge_mem_nhds (by norm_num : (0:ℝ)<1/2)),
    (smooth_rate hw).eventually (ge_mem_nhds zero_lt_one)] with n hbd hrel hfit hn hr' hs
  obtain ⟨R,A,hR,hi,hmean,hA,hgood⟩ := hbd
  let S := {X : Fin n → ℝ | ¬ Relative f X (w n) (c*relativeRate w n)}
  refine ⟨fun X => 4/h.a*R X,A ∪ S,fun X => mul_nonneg (by positivity) (hR X),
    hi.const_mul _,?_,?_,?_⟩
  · rw [integral_const_mul,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hmean (by positivity)
  · rw [add_div]
    exact (measureReal_union_le _ _).trans (add_le_add hA hrel)
  filter_upwards [hgood,hfit] with X hx hD hz
  simp only [S,Set.mem_union,Set.mem_ofPred_eq,not_or,not_not] at hz
  obtain ⟨h1,h2⟩ := smooth_good h.dens h.means ha h.regular.pos hn hr' hz.2 hD.valid
  have h3 := mul_le_mul_of_nonneg_left (h1.trans (add_le_add h2 le_rfl)) (sq_nonneg (δ n))
  linarith only [h3,hs,mul_le_mul_of_nonneg_left (hx hz.1) (show 0 ≤ 4/h.a by positivity)]

theorem Model.smooth_mean_abs (h : Model f g γ M) (hw : Dense w) (hb : Margin w b)
    (he : FittedRows f γ w b E)
    (hm : ∀ᶠ n in atTop, AEStronglyMeasurable (fun X => smoothDev f X (E n X)) (μ n)) :
    (∀ᶠ n in atTop, Integrable (fun X => smoothDev f X (E n X)) (μ n)) ∧
    Tendsto (fun n => ∫ X, |(δ n)^2*smoothDev f X (E n X) - allocation f g 0/2| ∂μ n)
      atTop (𝓝 0) := by
  exact h.band_smooth_mean_abs hw hb.band he (h.smooth_prob hw hb he) hm

end OracleCount.Penalised.Extreme.Fast
