module

public import TautString.Spread
public import TautString.Risk

/-! # The loss of the string converges in mean

`slope_l1`: E|n^{2/3} ∫(s - f)² - G ∫(f|f'|)^{2/3}| → 0 for the slope s of the string, also for a
tube chosen from the sample. The convergence of the risk is `slope_risk`. Here the squared error at x
is cut off at A²(1 + f'(x)²). The part above the cut-off is small in mean by the fourth moments. The
part below is an average of events that are local at x, so it does not vary (`spread_small`). -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.TautString
open GeneralPilot SharpRisk

variable {f : ℝ → ℝ} {lo hi : ℕ → ℝ} {S : (n : ℕ) → (Fin n → ℝ) → ℝ → ℝ} {x : ℝ}

/-- The cut-off at x. -/
def cutAt (f : ℝ → ℝ) (A x : ℝ) : ℝ := A*√(1 + deriv f x^2)

theorem cutAt_pos {A : ℝ} (hA : 0 < A) : 0 < cutAt f A x := by unfold cutAt; positivity
theorem cutAt_sq (A : ℝ) : cutAt f A x^2 = A^2*(1 + deriv f x^2) := by
  rw [cutAt, mul_pow, Real.sq_sqrt (by positivity)]
theorem cutAt_meas (A : ℝ) : Measurable (cutAt f A) := by
  unfold cutAt; exact ((((measurable_deriv f).pow_const 2).const_add 1).sqrt).const_mul _

/-- Points and levels. -/
def levels : Measure (ℝ × ℝ) := unitVol.prod (volume.restrict (Ioi 0))

instance : SFinite levels := by unfold levels; infer_instance

/-- The weight of a level t at x. -/
def levelWeight (f : ℝ → ℝ) (A : ℝ) (z : ℝ × ℝ) : ℝ := if z.2 ≤ cutAt f A z.1 then 2*z.2 else 0

theorem weight_meas (A : ℝ) : Measurable (levelWeight f A) :=
  Measurable.ite (measurableSet_le measurable_snd ((cutAt_meas A).comp measurable_fst))
    (measurable_snd.const_mul 2) measurable_const

/-- The square of min(y, M) as an integral over levels. -/
theorem level_sum {M y : ℝ} (hM : 0 ≤ M) (hy : 0 ≤ y) :
    IntegrableOn (fun t : ℝ => (if t ≤ M then 2*t else 0) * if t < y then (1:ℝ) else 0) (Ioi 0) ∧
    ∫ t in Ioi (0:ℝ), (if t ≤ M then 2*t else 0) * (if t < y then (1:ℝ) else 0) = min y M^2 := by
  have hm : 0 ≤ min y M := le_min hy hM
  have e : (fun t : ℝ => (if t ≤ M then 2*t else 0) * if t < y then (1:ℝ) else 0) =ᵐ[volume.restrict
      (Ioi 0)] (Ioc 0 (min y M)).indicator fun t => 2*t := by
    have h0 : ∀ᵐ t ∂(volume.restrict (Ioi (0:ℝ))), t ≠ y := by
      refine ae_restrict_of_ae (Measure.ae_ne volume y)
    filter_upwards [h0, ae_restrict_mem measurableSet_Ioi] with t h1 h2
    have h2 : 0 < t := h2
    by_cases h3 : t ≤ M <;> by_cases h4 : t < y
    · rw [ite_eq_left h3, ite_eq_left h4, indicator_of_mem (show t ∈ Ioc 0 (min y M) from ⟨h2, le_min h4.le h3⟩), mul_one]
    · rw [ite_eq_right h4, mul_zero, indicator_of_notMem]
      exact fun h : t ∈ Ioc 0 (min y M) => h4 (lt_of_le_of_ne (h.2.trans (min_le_left _ _)) h1)
    · rw [ite_eq_right h3, zero_mul, indicator_of_notMem fun h : t ∈ Ioc 0 (min y M) => h3 (h.2.trans (min_le_right _ _))]
    · rw [ite_eq_right h3, zero_mul, indicator_of_notMem fun h : t ∈ Ioc 0 (min y M) => h3 (h.2.trans (min_le_right _ _))]
  have hi : IntegrableOn (fun t : ℝ => 2*t) (Ioc 0 (min y M)) :=
    ((by fun_prop : Continuous fun t : ℝ => 2*t).continuousOn.integrableOn_Icc).mono_set
      Ioc_subset_Icc_self
  refine ⟨(((integrable_indicator_iff measurableSet_Ioc).2 hi).mono_measure
    Measure.restrict_le_self).congr e.symm, ?_⟩
  rw [integral_congr_ae e, integral_indicator measurableSet_Ioc, Measure.restrict_restrict
    measurableSet_Ioc, inter_eq_left.2 fun t (ht : t ∈ Ioc 0 (min y M)) => ht.1, ← intervalIntegral.integral_of_le hm,
    intervalIntegral.integral_const_mul, integral_id]
  ring

theorem weight_int (hf : H1Density f) {A : ℝ} (hA : 0 < A) : Integrable (levelWeight f A) levels := by
  have key (x : ℝ) : IntegrableOn (fun t => levelWeight f A (x, t)) (Ioi 0) ∧
      ∫ t in Ioi (0:ℝ), levelWeight f A (x, t) = cutAt f A x^2 := by
    have hc := cutAt_pos (f := f) (x := x) hA
    obtain ⟨h1, h2⟩ := level_sum (M := cutAt f A x) (y := cutAt f A x + 1) hc.le (by linarith)
    have e (t : ℝ) : (if t ≤ cutAt f A x then 2*t else 0) *
        (if t < cutAt f A x + 1 then (1:ℝ) else 0) = levelWeight f A (x, t) := by
      unfold levelWeight
      by_cases h : t ≤ cutAt f A x
      · rw [ite_eq_left h, ite_eq_left (by linarith), mul_one]
      · simp only [ite_eq_right h, zero_mul]
    simp only [e] at h1 h2
    exact ⟨h1, by rw [h2, min_eq_right (by linarith)]⟩
  refine (integrable_prod_iff (weight_meas A).aestronglyMeasurable).2
    ⟨ae_of_all _ fun x => (key x).1, ?_⟩
  have e (x : ℝ) : ∫ t in Ioi (0:ℝ), ‖levelWeight f A (x, t)‖ = A^2*(1 + deriv f x^2) := by
    rw [← cutAt_sq, ← (key x).2]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => Real.norm_of_nonneg ?_
    have ht : 0 < t := ht
    unfold levelWeight; split_ifs <;> positivity
  simp only [e]
  have h := (deriv_sq_int hf).const_mul (1/2)
  refine ((integrable_const 1).add (h.congr (ae_of_all _ fun x => ?_))).const_mul _
  change 1/2*(2*deriv f x^2) = deriv f x^2; ring

/-- The scaled error exceeds the level. -/
def above (f : ℝ → ℝ) (S : (n : ℕ) → (Fin n → ℝ) → ℝ → ℝ) (n : ℕ) : Set ((Fin n → ℝ) × (ℝ × ℝ)) :=
  {p | p.2.2 < cube n * |S n p.1 p.2.1 - ext f p.2.1|}

/-- The scaled loss with the cut-off. -/
def cutLoss (f : ℝ → ℝ) (S : (n : ℕ) → (Fin n → ℝ) → ℝ → ℝ) (A : ℝ) (n : ℕ) (X : Fin n → ℝ) : ℝ :=
  ∫ x, min (cube n * |S n X x - ext f x|) (cutAt f A x)^2 ∂unitVol

theorem above_meas (hf : H1Density f) {n : ℕ}
    (hS : Measurable (fun p : (Fin n → ℝ) × ℝ => S n p.1 p.2)) : MeasurableSet (above f S n) := by
  have h1 : Measurable fun p : (Fin n → ℝ) × (ℝ × ℝ) => S n p.1 p.2.1 :=
    hS.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  have h2 : Measurable fun p : (Fin n → ℝ) × (ℝ × ℝ) => ext f p.2.1 :=
    hf.dens.cont.measurable.comp (measurable_fst.comp measurable_snd)
  exact measurableSet_lt (measurable_snd.comp measurable_snd)
    ((continuous_abs.measurable.comp (h1.sub h2)).const_mul _)

theorem cutLoss_eq (hf : H1Density f) {A : ℝ} (hA : 0 < A) {n : ℕ}
    (hS : Measurable (fun p : (Fin n → ℝ) × ℝ => S n p.1 p.2)) (X : Fin n → ℝ) :
    total levels (levelWeight f A) (above f S n) X = cutLoss f S A n X := by
  have hi : Integrable (fun z : ℝ × ℝ => levelWeight f A z *
      (above f S n).indicator (fun _ => (1:ℝ)) (X, z)) levels := by
    refine (weight_int hf hA).mono ((weight_meas A).mul ((measurable_const.indicator
      (above_meas hf hS)).comp measurable_prodMk_left)).aestronglyMeasurable (ae_of_all _ fun z => ?_)
    rw [norm_mul]
    refine mul_le_of_le_one_right (norm_nonneg _) ?_
    by_cases h : (X, z) ∈ above f S n <;> simp [h]
  rw [total, levels, integral_prod _ hi, cutLoss]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  beta_reduce
  rw [← (level_sum (cutAt_pos (f := f) (x := x) hA).le
    (mul_nonneg (cube_nonneg n) (abs_nonneg _))).2]
  rfl

/-- **The loss with the cut-off does not vary.** -/
theorem cutLoss_spread (hf : H1Density f) (hp : PiecewiseMonotone f) (hl : Radius lo)
    (hr : Radius hi) (hS : SlopeOf f lo hi S) {A : ℝ} (hA : 0 < A) :
    Tendsto (fun n => ∫ X, |cutLoss f S A n X - ∫ Y, cutLoss f S A n Y ∂sampleLaw f n| ∂sampleLaw f n)
      atTop (𝓝 0) := by
  have hprob := hf.prob
  obtain ⟨T, hT⟩ := error_localized hf hp hl hr
  have hpt := slope_point hf hp hl hr hS
  let good (x : ℝ) : Prop := x ∈ Ioo (0:ℝ) 1 ∧ x ∉ T ∧ HasDerivAt f (deriv f x) x ∧
    Tendsto (fun n => pointRisk f S n x) atTop (𝓝 (tautG * (f x * |deriv f x|)^(2/3:ℝ)))
  have hgood : ∀ᵐ x ∂unitVol, good x := by
    have hne : ∀ᵐ x ∂unitVol, x ∉ T := by
      unfold unitVol
      exact ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.mp (T.finite_toSet.measure_zero _))
    filter_upwards [deriv_ae hf, hne, hpt] with x h1 h2 h3 using ⟨h1.1, h2, h1.2.1, h3⟩
  let P (n : ℕ) (z : ℝ × ℝ) : Set (Fin n → ℝ) := {X | (X, z) ∈ above f S n}
  -- at the points with f'(x) = 0 the events are rare
  have flat (x t : ℝ) (hx : good x) (ht : 0 < t) (h0 : deriv f x = 0) :
      Tendsto (fun n => (sampleLaw f n).real (P n (x, t))) atTop (𝓝 0) := by
    have h1 := hx.2.2.2
    rw [h0, abs_zero, mul_zero, Real.zero_rpow (by norm_num), mul_zero] at h1
    have h2 := h1.div_const (t^2)
    rw [zero_div] at h2
    obtain ⟨C, hC, hdom⟩ := slope_dom hf hp hl hr
    refine squeeze_zero' (.of_forall fun n => measureReal_nonneg) ?_ h2
    filter_upwards [hS, hdom S hS 1 one_pos] with n hn ⟨z, _, _, _, z4⟩
    have hi := (z4 x hx.1).1.const_mul (cube n^2)
    have h3 := mul_meas_ge_le_integral_of_nonneg (μ := sampleLaw f n)
      (f := fun X => cube n^2 * |S n X x - ext f x|^2) (ae_of_all _ fun X => by positivity) hi (t^2)
    rw [le_div_iff₀ (by positivity), mul_comm]
    refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono fun X hX => ?_) (sq_nonneg t))
      (h3.trans_eq (integral_const_mul _ _))
    have hX : t < cube n * |S n X x - ext f x| := hX
    change t^2 ≤ cube n^2 * |S n X x - ext f x|^2
    rw [← mul_pow]; exact pow_le_pow_left₀ ht.le hX.le 2
  have hz : ∀ᵐ z ∂levels, good z.1 ∧ 0 < z.2 := by
    refine (Measure.quasiMeasurePreserving_fst.ae hgood).and ?_
    exact Measure.quasiMeasurePreserving_snd.ae (p := fun t => 0 < t)
      (ae_restrict_mem measurableSet_Ioi)
  have hzz : ∀ᵐ p ∂levels.prod levels, (good p.1.1 ∧ 0 < p.1.2) ∧ (good p.2.1 ∧ 0 < p.2.2) ∧
      p.1.1 ≠ p.2.1 := by
    refine (Measure.quasiMeasurePreserving_fst.ae hz).and ((Measure.quasiMeasurePreserving_snd.ae
      hz).and ?_)
    have hms : MeasurableSet {p : (ℝ × ℝ) × (ℝ × ℝ) | ¬ p.1.1 ≠ p.2.1} := by
      simp only [not_not]
      exact measurableSet_eq_fun (by fun_prop) (by fun_prop)
    refine (Measure.measure_prod_null hms).2 (ae_of_all _ fun z => ?_)
    have e : Prod.mk z ⁻¹' {p : (ℝ × ℝ) × (ℝ × ℝ) | ¬ p.1.1 ≠ p.2.1} = {z.1} ×ˢ univ := by
      ext q; simp [eq_comm]
    beta_reduce
    rw [e, levels, Measure.prod_prod]
    simp [unitVol]
  have key := spread_small (P := fun n => sampleLaw f n) (ν := levels) (E := fun n => above f S n)
    (hS.mono fun n h => above_meas hf h.1) (weight_int hf hA) (hzz.mono fun p ⟨⟨g1, t1⟩, ⟨g2, t2⟩, hne⟩ => ?_)
  · refine key.congr' (hS.mono fun n h => ?_)
    simp only [cutLoss_eq hf hA h.1]
  · by_cases h1 : deriv f p.1.1 = 0
    · refine squeeze_zero_norm (fun n => ?_) (flat p.1.1 p.1.2 g1 t1 h1)
      rw [Real.norm_eq_abs, abs_le]
      have a1 : (sampleLaw f n).real (both (above f S n) p) ≤ (sampleLaw f n).real (P n p.1) :=
        measureReal_mono fun X hX => hX.1
      have a2 : 0 ≤ (sampleLaw f n).real (both (above f S n) p) := measureReal_nonneg
      have a3 : 0 ≤ (sampleLaw f n).real (P n p.1) := measureReal_nonneg
      have a4 : 0 ≤ (sampleLaw f n).real (P n p.2) := measureReal_nonneg
      have a5 : (sampleLaw f n).real (P n p.2) ≤ 1 := measureReal_le_one
      change _ ≤ _ - (sampleLaw f n).real (P n p.1) * (sampleLaw f n).real (P n p.2) ∧
        _ - (sampleLaw f n).real (P n p.1) * (sampleLaw f n).real (P n p.2) ≤ _
      constructor <;> nlinarith
    by_cases h2 : deriv f p.2.1 = 0
    · refine squeeze_zero_norm (fun n => ?_) (flat p.2.1 p.2.2 g2 t2 h2)
      rw [Real.norm_eq_abs, abs_le]
      have a1 : (sampleLaw f n).real (both (above f S n) p) ≤ (sampleLaw f n).real (P n p.2) :=
        measureReal_mono fun X hX => hX.2
      have a2 : 0 ≤ (sampleLaw f n).real (both (above f S n) p) := measureReal_nonneg
      have a3 : 0 ≤ (sampleLaw f n).real (P n p.2) := measureReal_nonneg
      have a4 : 0 ≤ (sampleLaw f n).real (P n p.1) := measureReal_nonneg
      have a5 : (sampleLaw f n).real (P n p.1) ≤ 1 := measureReal_le_one
      change _ ≤ _ - (sampleLaw f n).real (P n p.1) * (sampleLaw f n).real (P n p.2) ∧
        _ - (sampleLaw f n).real (P n p.1) * (sampleLaw f n).real (P n p.2) ≤ _
      constructor <;> nlinarith
    · have q := (hT p.1.1 g1.1 g1.2.1 g1.2.2.1 h1 S hS p.1.2).pair hf g1.1 g2.1 hne
        (hT p.2.1 g2.1 g2.2.1 g2.2.2.1 h2 S hS p.2.2)
      refine q.congr fun n => ?_
      rfl

end OracleCount.TautString
