module
public import Penalised.FastSmoothMean
public import Penalised.FastKL
import Mathlib.Tactic

/-! Identification with the extended-valued forward KL between probability laws. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast
open Real MeasureTheory Set Filter Topology InformationTheory
open scoped Classical ENNReal

variable {n : ℕ} {X : Fin n → ℝ} {D : Bins} {f g : ℝ → ℝ}

private theorem bin_lintegral (hd : FreePartition D) (F : ℝ → ℝ) (Y : ℝ × ℝ → ℝ → ℝ)
    (hc : ∀ e, Continuous (Y e))
    (he : ∀ e ∈ D, ∀ t ∈ Ico e.1 e.2, F t = Y e t)
    (hp : ∀ e ∈ D, ∀ t ∈ Icc e.1 e.2, 0 ≤ Y e t) :
    (∫⁻ t in Ioc (0:ℝ) 1, ENNReal.ofReal (F t)) =
      ENNReal.ofReal (∑ e ∈ D, ∫ t in e.1..e.2, Y e t) := by
  have hu : Ico (0:ℝ) 1 = ⋃ e ∈ D, Ico e.1 e.2 := by
    ext t
    simp only [mem_iUnion,exists_prop]
    refine ⟨hd.covers t,?_⟩
    rintro ⟨e,he',ht⟩
    have ho := hd.proper e he'
    exact ⟨ho.1.trans ht.1,ht.2.trans_le ho.2.2⟩
  rw [← Measure.restrict_congr_set Ico_ae_eq_Ioc,hu,
    lintegral_biUnion_finset hd.disjoint (fun _ _ => measurableSet_Ico),
    ENNReal.ofReal_sum_of_nonneg (fun e he' =>
      intervalIntegral.integral_nonneg (hd.proper e he').2.1.le (hp e he'))]
  apply Finset.sum_congr rfl
  intro e he'
  rw [setLIntegral_congr_fun measurableSet_Ico (show EqOn (fun t => ENNReal.ofReal (F t))
    (fun t => ENNReal.ofReal (Y e t)) (Ico e.1 e.2) from
      fun t ht => congrArg _ (he e he' t ht)),Measure.restrict_congr_set Ico_ae_eq_Ioc,
    intervalIntegral.integral_of_le (hd.proper e he').2.1.le,
    ofReal_integral_eq_lintegral_ofReal ((hc e).integrableOn_Icc.mono_set Ioc_subset_Icc_self)]
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact hp e he' t (Ioc_subset_Icc_self ht)

private theorem blend_pos (hn : 2 ≤ n) (hd : FreePartition D) (X : Fin n → ℝ)
    (e) (he : e ∈ D) : 0 < blend n (sampleHeight X e.1 e.2) := by
  have : 0 < n := by omega
  exact (by positivity : 0 < 1/(n:ℝ)).trans_le (blend_floor hn
    (div_nonneg (mass_bounds X _ _).1 (sub_nonneg.mpr (hd.proper _ he).2.1.le)))

theorem smoothed_prob (hn : 2 ≤ n) (hd : FreePartition D)
    (hx : ∀ i, X i ∈ Ioo (0:ℝ) 1) : IsProbabilityMeasure (densLaw (smoothed X D)) := by
  have hu := (unit_partition (G := 1) (by decide)).free
  have hs := (refines_unit hd).sum_sampleMass hu hd (b := (0,1)) (by simp) X
  rw [children_unit hd,sampleMass_unit X (by omega) hx] at hs
  have hw : ∑ e ∈ D, (e.2-e.1) = 1 := by
    simpa using sum_integral_eq hd (intervalIntegrable_const (c := (1:ℝ)))
  constructor
  rw [densLaw,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    bin_lintegral hd (smoothed X D) (fun e _ => blend n (sampleHeight X e.1 e.2))
      (fun _ => continuous_const) (fun _ he _ ht => congrArg _ (hd.histogram_eq X he ht))
      (fun e he _ _ => (blend_pos hn hd X e he).le)]
  have eq (e) (he : e ∈ D) : (∫ _t in e.1..e.2, blend n (sampleHeight X e.1 e.2)) =
      (1-1/(n:ℝ))*sampleMass X e.1 e.2 + 1/n*(e.2-e.1) := by
    rw [intervalIntegral.integral_const,smul_eq_mul,blend,sampleHeight]
    have := (sub_pos.mpr (hd.proper e he).2.1).ne'
    field_simp
  rw [Finset.sum_congr rfl eq,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,hs,hw]
  simp

private theorem density_kl (hf : Dens f g) (hp : ∀ t ∈ Icc (0:ℝ) 1, 0 < f t)
    {q : ℝ → ℝ} (hq : Measurable q) (hpos : ∀ t ∈ Ico (0:ℝ) 1, 0 < q t)
    [IsProbabilityMeasure (densLaw q)] :
    klDiv (densLaw f) (densLaw q) =
      ∫⁻ t in Ioc (0:ℝ) 1, ENNReal.ofReal (dev (f t) (q t)/2) := by
  let m := volume.restrict (Ioc (0:ℝ) 1)
  let Q := fun t => ENNReal.ofReal (q t)
  have := hf.prob
  have hm : Measurable Q := hq.ennreal_ofReal
  have he : ∀ᵐ x ∂m, x ∈ Ico (0:ℝ) 1 := by
    unfold m
    rw [← Measure.restrict_congr_set Ico_ae_eq_Ioc]
    exact ae_restrict_mem measurableSet_Ico
  have hn : ∀ᵐ x ∂m, Q x ≠ 0 :=
    he.mono fun x hx => (ENNReal.ofReal_pos.mpr (hpos x hx)).ne'
  have hac : densLaw f ≪ densLaw q := (withDensity_absolutelyContinuous _ _).trans
    (withDensity_absolutelyContinuous' hm.aemeasurable hn)
  have hr := Measure.rnDeriv_withDensity_right (densLaw f) m hm.aemeasurable hn
    (ae_of_all _ fun _ => ENNReal.ofReal_ne_top)
  have hl := Measure.rnDeriv_withDensity m hf.cont.measurable.ennreal_ofReal
  rw [klDiv_eq_lintegral_klFun_of_ac hac]
  change (∫⁻ x, ENNReal.ofReal (klFun (((densLaw f).rnDeriv (densLaw q)) x).toReal)
    ∂m.withDensity Q) = _
  rw [lintegral_withDensity_eq_lintegral_mul _ hm (by fun_prop)]
  apply lintegral_congr_ae
  filter_upwards [he,hr,hl] with x hx hr' hl'
  have hy := hpos x hx
  have hx' := hp x (Ico_subset_Icc_self hx)
  change (densLaw f).rnDeriv (densLaw q) x = (Q x)⁻¹ * (densLaw f).rnDeriv m x at hr'
  change (densLaw f).rnDeriv m x = ENNReal.ofReal (f x) at hl'
  rw [Pi.mul_apply,hr',hl']
  unfold Q
  rw [ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_ofReal hx'.le,
    ENNReal.toReal_ofReal hy.le,← ENNReal.ofReal_mul hy.le,inv_mul_eq_div,dev_formula hx' hy]
  congr 1
  unfold klFun
  field_simp
  ring

theorem smooth_kl_eq (hf : Dens f g) (hp : ∀ t ∈ Icc (0:ℝ) 1, 0 < f t)
    (hn : 2 ≤ n) (hd : FreePartition D) (hx : ∀ i, X i ∈ Ioo (0:ℝ) 1) :
    klDiv (densLaw f) (densLaw (smoothed X D)) = ENNReal.ofReal (smoothDev f X D/2) := by
  have := smoothed_prob hn hd hx
  have hq : Measurable (smoothed X D) := by
    have hm : Measurable (histogram X D) :=
      Finset.measurable_fun_sum _ fun _ _ => measurable_const.indicator measurableSet_Ico
    unfold smoothed blend
    fun_prop
  have hy (t) (ht : t ∈ Ico (0:ℝ) 1) : 0 < smoothed X D t := by
    obtain ⟨e,he,ht'⟩ := hd.covers t ht
    rw [smoothed,hd.histogram_eq X he ht']
    exact blend_pos hn hd X e he
  rw [density_kl hf hp hq hy,bin_lintegral hd _
    (fun e t => dev (f t) (blend n (sampleHeight X e.1 e.2))/2)
    (fun _ => (dev_cont hf.cont _).div_const _)
    (fun e he t ht => by rw [smoothed,hd.histogram_eq X he ht])
    (fun e he t ht => div_nonneg (dev_nn
      (hp _ (Icc_subset_Icc (hd.proper e he).1 (hd.proper e he).2.2 ht))
      (blend_pos hn hd X e he)) (by norm_num))]
  simp only [intervalIntegral.integral_div,← Finset.sum_div,smoothDev]

def smoothKL (f : ℝ → ℝ) (X : Fin n → ℝ) (D : Bins) :=
  klDiv (densLaw f) (densLaw (smoothed X D))

variable {γ M : ℝ} {w b : ℕ → ℝ} {E : Fit}
local notation "δ" => countScale (Fast.gap w)
local notation "μ" => iidLaw (densLaw f)

/-- Ordinary forward KL, in nats. Finiteness is part of the conclusion
so that the conversion to a real number cannot hide an infinite risk. -/
theorem Model.expected_smooth_kl (h : Model f g γ M) (hw : Dense w) (hb : Margin w b)
    (he : FittedRows f γ w b E)
    (hm : ∀ᶠ n in atTop, AEMeasurable (fun X => smoothKL f X (E n X)) (μ n)) :
    (∀ᶠ n in atTop, (∫⁻ X, smoothKL f X (E n X) ∂μ n) < ∞) ∧
    Tendsto (fun n => (δ n)^2 * (∫⁻ X, smoothKL f X (E n X) ∂μ n).toReal)
      atTop (𝓝 (allocation f g 0/4)) := by
  have := h.dens.prob
  let Y := fun (n : ℕ) (X : Fin n → ℝ) => smoothDev f X (E n X)
  have hall : ∀ᶠ n in atTop, ∀ᵐ X ∂μ n,
      0 ≤ Y n X ∧ smoothKL f X (E n X) = ENNReal.ofReal (Y n X/2) := by
    filter_upwards [he,eventually_ge_atTop 2,hw.scales.mass_top.eventually (eventually_ge_atTop 1),
      hw.gap_top.eventually (eventually_ge_atTop 1)] with n hfit hn hn' hl
    have hu := hl.trans ((one_le_div (zero_lt_one.trans_le hl)).mp hn')
    filter_upwards [hfit,h.dens.reg n] with X hx hX
    exact ⟨(smooth_crude h.dens h.regular.pos hn hu hx.valid).1,
      smooth_kl_eq h.dens h.regular.pos hn hx.valid.1 hX.mem⟩
  have hmeas : ∀ᶠ n in atTop, AEStronglyMeasurable (Y n) (μ n) := by
    filter_upwards [hm,hall] with n hm' hn
    refine (hm'.ennreal_toReal.aestronglyMeasurable.const_mul (2:ℝ)).congr ?_
    filter_upwards [hn] with X hx
    rw [hx.2,ENNReal.toReal_ofReal (div_nonneg hx.1 (by norm_num))]
    ring
  obtain ⟨hi,ht⟩ := h.smooth_mean_abs hw hb he hmeas
  have hmean : ∀ᶠ n in atTop, (∫⁻ X, smoothKL f X (E n X) ∂μ n) =
      ENNReal.ofReal ((∫ X, Y n X ∂μ n)/2) := by
    filter_upwards [hi,hall] with n hi' hn
    rw [← integral_div,ofReal_integral_eq_lintegral_ofReal (hi'.div_const 2)
      (hn.mono fun _ hx => div_nonneg hx.1 (by norm_num))]
    exact lintegral_congr_ae (hn.mono fun _ hx => hx.2)
  refine ⟨hmean.mono fun n hn => hn.trans_lt ENNReal.ofReal_lt_top,?_⟩
  have hlim : Tendsto (fun n => (δ n)^2 * ∫ X, Y n X ∂μ n)
      atTop (𝓝 (allocation f g 0/2)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ ht
    filter_upwards [hi] with n hn
    rw [Real.dist_eq,← integral_const_mul]
    refine le_trans (le_of_eq ?_) (abs_integral_le_integral_abs
      (f := fun X => (δ n)^2*Y n X-allocation f g 0/2))
    rw [integral_sub (hn.const_mul _) (integrable_const _),integral_const,probReal_univ,one_smul]
  have hh := hlim.div_const 2
  rw [show allocation f g 0/2/2 = allocation f g 0/4 by ring] at hh
  apply hh.congr'
  filter_upwards [hmean,hall] with n hn hx
  rw [hn,ENNReal.toReal_ofReal (div_nonneg (integral_nonneg_of_ae (hx.mono fun _ h => h.1))
    (by norm_num)),mul_div_assoc]

end OracleCount.Penalised.Extreme.Fast
