module

public import WeakTrend.Line
import StringSlope.Rare
import Mathlib.Tactic

/-! # The two signs cannot be told apart

For the densities 1 ± b(x-1/2) no estimator, with or without a random seed, has a worst risk much
below b²/12, the risk of the constant 1 (`two_point`). The sample laws are compared with the
uniform law through the second moment of the likelihood ratio. -/

open MeasureTheory Set Finset OracleCount.GeneralPilot
open scoped ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.WeakTrend

variable {n : ℕ} {b : ℝ} {Ω : Type*} [MeasurableSpace Ω]

/-- The uniform law on [0,1]. -/
def unif : Measure ℝ := volume.restrict (Set.Ioc 0 1)

instance : IsProbabilityMeasure unif := ⟨by simp [unif]⟩

/-- The integrated squared error of an estimator at the sample X, as a mean over the seed. -/
def seedLoss (P : Measure Ω) (f : ℝ → ℝ) (q : (Fin n → ℝ) → Ω → ℝ → ℝ) (X : Fin n → ℝ) : ℝ≥0∞ :=
  ∫⁻ s, (∫⁻ x in Set.Ioc (0:ℝ) 1, ENNReal.ofReal ((q X s x - f x)^2)) ∂P

/-- The mean integrated squared error of an estimator that may use a seed with law P. -/
def estRisk (P : Measure Ω) (f : ℝ → ℝ) (q : (Fin n → ℝ) → Ω → ℝ → ℝ) : ℝ≥0∞ :=
  ∫⁻ X, seedLoss P f q X ∂sampleLaw f n

/-- The estimator is jointly measurable in the sample, the seed and the point. -/
def Est (q : (Fin n → ℝ) → Ω → ℝ → ℝ) : Prop :=
  Measurable fun p : (Fin n → ℝ) × Ω × ℝ => q p.1 p.2.1 p.2.2

theorem Est.at {α : Type*} [MeasurableSpace α] {q : (Fin n → ℝ) → Ω → ℝ → ℝ} (hq : Est q)
    {u : α → Fin n → ℝ} {v : α → Ω} {w : α → ℝ} (hu : Measurable u) (hv : Measurable v)
    (hw : Measurable w) : Measurable fun a => q (u a) (v a) (w a) :=
  Measurable.comp hq (hu.prodMk (hv.prodMk hw))

/-! ### The likelihood ratio -/

theorem unif_density {g : ℝ → ℝ≥0∞} (hg : Measurable g) [SigmaFinite (unif.withDensity g)] (n : ℕ) :
    Measure.pi (fun _ : Fin n => unif.withDensity g) =
      (Measure.pi fun _ : Fin n => unif).withDensity fun x => ∏ l, g (x l) := by
  refine Measure.pi_eq fun S hS => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hS), ← lintegral_indicator (.univ_pi hS)]
  have h1 (x : Fin n → ℝ) : (Set.univ.pi S).indicator (fun x => ∏ l, g (x l)) x =
      ∏ l, (S l).indicator g (x l) := by
    by_cases hx : x ∈ Set.univ.pi S
    · rw [indicator_of_mem hx]
      exact Finset.prod_congr rfl fun l _ => (indicator_of_mem (hx l trivial) _).symm
    · rw [indicator_of_notMem hx]
      simp only [Set.mem_univ_pi, not_forall] at hx
      obtain ⟨l, hl⟩ := hx
      exact (Finset.prod_eq_zero (mem_univ l) (indicator_of_notMem hl _)).symm
  simp only [h1]
  rw [StringSlope.lintegral_prod_coord fun l => hg.indicator (hS l)]
  exact Finset.prod_congr rfl fun l _ => by
    rw [lintegral_indicator (hS l), withDensity_apply _ (hS l)]

/-- The density of one observation. -/
def wpos (b x : ℝ) : ℝ := (ENNReal.ofReal (wline b x)).toReal

theorem wpos_nonneg (b x : ℝ) : 0 ≤ wpos b x := ENNReal.toReal_nonneg

theorem wpos_meas (b : ℝ) : Measurable (wpos b) :=
  (wline_cont b).measurable.ennreal_ofReal.ennreal_toReal

theorem wpos_eq (hb : |b| < 2) {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) : wpos b x = wline b x :=
  ENNReal.toReal_ofReal ((wline_h1 hb).nonneg x hx)

theorem wpos_int (hb : |b| < 2) (k : ℕ) :
    ∫ x, wpos b x ^ k ∂unif = ∫ x in (0:ℝ)..1, wline b x ^ k := by
  rw [intervalIntegral.integral_of_le zero_le_one, unif]
  exact setIntegral_congr_fun measurableSet_Ioc fun x hx => by
    simp only [wpos_eq hb (Set.Ioc_subset_Icc_self hx)]

theorem wpos_one (hb : |b| < 2) : ∫ x, wpos b x ∂unif = 1 := by
  have h := wpos_int hb 1
  simp only [pow_one] at h
  rw [h, wline_int, wcdf_one, wcdf_zero, sub_zero]

theorem wline_sq (b : ℝ) : ∫ x in (0:ℝ)..1, (wline b x - 1)^2 = b^2/12 := by
  have hd (x : ℝ) : HasDerivAt (fun x => b^2*(x-1/2)^3/3) ((wline b x - 1)^2) x := by
    have h := ((((hasDerivAt_id' x).sub_const (1/2)).pow 3).const_mul (b^2)).div_const 3
    refine h.congr_deriv ?_
    unfold wline; norm_num; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    (by apply Continuous.intervalIntegrable; unfold wline; fun_prop)]
  ring

theorem wpos_two (hb : |b| < 2) : ∫ x, wpos b x ^ 2 ∂unif = 1 + b^2/12 := by
  rw [wpos_int hb 2]
  have h := wline_sq b
  have h1 := wline_int b 0 1
  rw [wcdf_one, wcdf_zero, sub_zero] at h1
  have h2 : ∫ x in (0:ℝ)..1, wline b x ^ 2 =
      ∫ x in (0:ℝ)..1, ((wline b x - 1)^2 + (2*wline b x - 1)) :=
    intervalIntegral.integral_congr fun x _ => by ring
  have hc := wline_cont b
  rw [h2, intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop), h, intervalIntegral.integral_sub
    (by apply Continuous.intervalIntegrable; fun_prop) (by simp),
    intervalIntegral.integral_const_mul, h1]
  norm_num; ring

/-- The likelihood ratio of the sample. -/
def lik (b : ℝ) (X : Fin n → ℝ) : ℝ := ∏ i, wpos b (X i)

theorem lik_meas (b : ℝ) : Measurable (lik (n := n) b) :=
  Finset.measurable_fun_prod _ fun i _ => (wpos_meas b).comp (measurable_pi_apply i)

theorem wpos_le (hb : |b| < 2) : ∀ᵐ x ∂unif, wpos b x ≤ 2 := by
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  rw [wpos_eq hb (Set.Ioc_subset_Icc_self hx), wline]
  have := abs_lt.mp hb
  nlinarith [hx.1, hx.2]

theorem lik_sq (X : Fin n → ℝ) : lik b X ^ 2 = ∏ i, wpos b (X i) ^ 2 := by
  rw [lik, Finset.prod_pow]

theorem lik_one (hb : |b| < 2) : ∫ X, lik b X ∂(Measure.pi fun _ : Fin n => unif) = 1 := by
  simp only [lik]
  rw [integral_fintype_prod_eq_pow (fun x => wpos b x), wpos_one hb, one_pow]

theorem lik_two (hb : |b| < 2) :
    ∫ X, lik b X ^ 2 ∂(Measure.pi fun _ : Fin n => unif) = (1 + b^2/12)^n := by
  simp only [lik_sq]
  rw [integral_fintype_prod_eq_pow (fun x => wpos b x ^ 2), wpos_two hb, Fintype.card_fin]

theorem lik_int (hb : |b| < 2) : Integrable (lik (n := n) b) (Measure.pi fun _ : Fin n => unif) := by
  by_contra h
  have := lik_one (n := n) hb
  rw [integral_undef h] at this; norm_num at this

theorem lik_int2 (hb : |b| < 2) :
    Integrable (fun X => lik (n := n) b X ^ 2) (Measure.pi fun _ : Fin n => unif) := by
  by_contra h
  have h1 := lik_two (n := n) hb
  rw [integral_undef h] at h1
  have : 0 < (1 + b^2/12)^n := by positivity
  linarith

/-- The mean of a bounded function under the density with slope b. -/
theorem mean_lik (hb : |b| < 2) (φ : (Fin n → ℝ) → ℝ) : ∫ X, φ X ∂sampleLaw (wline b) n =
    ∫ X, lik b X * φ X ∂(Measure.pi fun _ : Fin n => unif) := by
  have hg : Measurable fun x => ENNReal.ofReal (wline b x) := (wline_cont b).measurable.ennreal_ofReal
  have := (wline_h1 hb).prob
  have : IsProbabilityMeasure (unif.withDensity fun x => ENNReal.ofReal (wline b x)) := this
  have e : sampleLaw (wline b) n = _ := unif_density hg n
  rw [e, integral_withDensity_eq_integral_toReal_smul
    (f := fun x : Fin n → ℝ => ∏ l, ENNReal.ofReal (wline b (x l))) (Finset.measurable_fun_prod _ fun i _ => hg.comp (measurable_pi_apply i))
    (ae_of_all _ fun X => ENNReal.prod_lt_top fun i _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_prod, smul_eq_mul]; rfl

/-- A function with values in [0,2c] has nearly the same mean as under the uniform law. -/
theorem mean_ge (hb : |b| < 2) {φ : (Fin n → ℝ) → ℝ} (hφ : Measurable φ) {c η : ℝ}
    (hη : 0 < η) (h0 : ∀ X, 0 ≤ φ X) (h1 : ∀ X, φ X ≤ 2*c) :
    ∫ X, φ X ∂(Measure.pi fun _ : Fin n => unif) - c*(((1+b^2/12)^n - 1)/η + η) ≤
      ∫ X, φ X ∂sampleLaw (wline b) n := by
  have hφi : Integrable φ (Measure.pi fun _ : Fin n => unif) :=
    Integrable.of_bound hφ.aestronglyMeasurable (2*c) (ae_of_all _ fun X => by
      rw [Real.norm_of_nonneg (h0 X)]; exact h1 X)
  have hi1 := lik_int (n := n) hb
  have hi2 := lik_int2 (n := n) hb
  have hiφ : Integrable (fun X => lik b X * φ X) (Measure.pi fun _ : Fin n => unif) :=
    hi1.mul_bdd (c := 2*c) hφ.aestronglyMeasurable (ae_of_all _ fun X => by
      rw [Real.norm_of_nonneg (h0 X)]; exact h1 X)
  have k0 : Integrable (fun X : Fin n → ℝ => lik b X ^ 2 - 2*lik b X)
      (Measure.pi fun _ : Fin n => unif) := hi2.sub (hi1.const_mul 2)
  have k1 : Integrable (fun X : Fin n → ℝ => lik b X ^ 2 - 2*lik b X + 1)
      (Measure.pi fun _ : Fin n => unif) := k0.add (integrable_const 1)
  have k2 : Integrable (fun X : Fin n → ℝ => (lik b X ^ 2 - 2*lik b X + 1)/η)
      (Measure.pi fun _ : Fin n => unif) := k1.div_const η
  have hr : Integrable (fun X : Fin n → ℝ => c*((lik b X ^ 2 - 2*lik b X + 1)/η + η))
      (Measure.pi fun _ : Fin n => unif) :=
    (k2.add (integrable_const η)).const_mul c
  have e : ∫ X : Fin n → ℝ, c*((lik b X ^ 2 - 2*lik b X + 1)/η + η) ∂(Measure.pi fun _ => unif) =
      c*(((1+b^2/12)^n - 1)/η + η) := by
    rw [integral_const_mul, integral_add k2 (integrable_const η), integral_div,
      integral_add k0 (integrable_const 1),
      integral_sub hi2 (hi1.const_mul 2), integral_const_mul, lik_one hb, lik_two hb]
    simp only [integral_const, probReal_univ, one_smul]; ring
  rw [mean_lik hb, ← e, ← integral_sub hφi hr]
  refine integral_mono (hφi.sub hr) hiφ fun X => ?_
  have hc : 0 ≤ c := by linarith [h0 X, h1 X]
  have a1 : |lik b X - 1| * φ X ≤ |lik b X - 1| * (2*c) := by gcongr; exact h1 X
  have a2 : -(|lik b X - 1| * φ X) ≤ (lik b X - 1)*φ X := by
    rw [← neg_mul]; exact mul_le_mul_of_nonneg_right (neg_abs_le _) (h0 X)
  have a3 : 2*|lik b X - 1| ≤ (lik b X - 1)^2/η + η := by
    have : 0 ≤ (|lik b X - 1| - η)^2/η := by positivity
    have e2 : (|lik b X - 1| - η)^2/η = (lik b X - 1)^2/η + η - 2*|lik b X - 1| := by
      rw [← sq_abs (lik b X - 1)]; field_simp; ring
    linarith
  have a4 := mul_le_mul_of_nonneg_left a3 hc
  have e3 : lik b X ^ 2 - 2*lik b X + 1 = (lik b X - 1)^2 := by ring
  simp only
  rw [e3]
  nlinarith

/-! ### Both signs together -/

theorem seedLoss_meas {P : Measure Ω} [SFinite P] {f : ℝ → ℝ} (hf : Measurable f)
    {q : (Fin n → ℝ) → Ω → ℝ → ℝ} (hq : Est q) : Measurable (seedLoss P f q) := by
  have h1 : Measurable fun p : ((Fin n → ℝ) × Ω) × ℝ =>
      ENNReal.ofReal ((q p.1.1 p.1.2 p.2 - f p.2)^2) :=
    (((hq.at (measurable_fst.comp measurable_fst) (measurable_snd.comp measurable_fst) measurable_snd).sub
      (hf.comp measurable_snd)).pow_const 2).ennreal_ofReal
  exact (h1.lintegral_prod_right' (ν := volume.restrict (Set.Ioc (0:ℝ) 1))).lintegral_prod_right'

theorem seedLoss_add {P : Measure Ω} [IsProbabilityMeasure P] {q : (Fin n → ℝ) → Ω → ℝ → ℝ}
    (hq : Est q) (X : Fin n → ℝ) :
    ENNReal.ofReal (2*(b^2/12)) ≤ seedLoss P (wline b) q X + seedLoss P (wline (-b)) q X := by
  have hm (a : ℝ) : Measurable fun p : Ω × ℝ => ENNReal.ofReal ((q X p.1 p.2 - wline a p.2)^2) :=
    (((hq.at measurable_const measurable_fst measurable_snd).sub
      ((wline_cont a).measurable.comp measurable_snd)).pow_const 2).ennreal_ofReal
  have h1 (s : Ω) : ENNReal.ofReal (2*(b^2/12)) ≤
      (∫⁻ x in Set.Ioc (0:ℝ) 1, ENNReal.ofReal ((q X s x - wline b x)^2)) +
        ∫⁻ x in Set.Ioc (0:ℝ) 1, ENNReal.ofReal ((q X s x - wline (-b) x)^2) := by
    have hs : Measurable fun x => ENNReal.ofReal ((q X s x - wline b x)^2) :=
      (hm b).comp (measurable_const.prodMk measurable_id : Measurable fun x : ℝ => (s, x))
    rw [← lintegral_add_left hs]
    have e : ENNReal.ofReal (2*(b^2/12)) =
        ∫⁻ x in Set.Ioc (0:ℝ) 1, ENNReal.ofReal (2*(wline b x - 1)^2) := by
      have hc : Continuous fun x => 2*(wline b x - 1)^2 := by have := wline_cont b; fun_prop
      rw [← ofReal_integral_eq_lintegral_ofReal
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp (hc.intervalIntegrable 0 1))
        (ae_of_all _ fun x => by positivity), ← intervalIntegral.integral_of_le zero_le_one,
        intervalIntegral.integral_const_mul, wline_sq]
    rw [e]
    refine lintegral_mono fun x => ?_
    rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have : (q X s x - wline b x)^2 + (q X s x - wline (-b) x)^2 =
      2*(q X s x - 1)^2 + 2*(wline b x - 1)^2 := by unfold wline; ring
    rw [this]; linarith [sq_nonneg (q X s x - 1)]
  unfold seedLoss
  rw [← lintegral_add_left ((hm b).lintegral_prod_right')]
  calc _ = ∫⁻ _, ENNReal.ofReal (2*(b^2/12)) ∂P := by simp
    _ ≤ _ := lintegral_mono h1

theorem estRisk_ge {P : Measure Ω} [SFinite P] (hb : |b| < 2) {q : (Fin n → ℝ) → Ω → ℝ → ℝ}
    (hq : Est q) (c : ℝ) :
    ENNReal.ofReal (∫ X, (min (seedLoss P (wline b) q X) (ENNReal.ofReal c)).toReal
      ∂sampleLaw (wline b) n) ≤ estRisk P (wline b) q := by
  have := (wline_h1 hb).prob
  have hm : Measurable fun X => min (seedLoss P (wline b) q X) (ENNReal.ofReal c) :=
    (seedLoss_meas (wline_cont b).measurable hq).min measurable_const
  rw [integral_toReal hm.aemeasurable (ae_of_all _ fun X => (min_le_right _ _).trans_lt
    ENNReal.ofReal_lt_top)]
  exact ENNReal.ofReal_toReal_le.trans (lintegral_mono fun X => min_le_left _ _)

/-- **The two signs cannot be told apart.** Every estimator has nearly the risk of the constant
1 for one of the signs. -/
theorem two_point {P : Measure Ω} [IsProbabilityMeasure P] (hb : |b| < 2)
    {q : (Fin n → ℝ) → Ω → ℝ → ℝ} (hq : Est q) {η : ℝ} (hη : 0 < η) :
    ENNReal.ofReal (b^2/12*(1 - (((1+b^2/12)^n - 1)/η + η))) ≤
      max (estRisk P (wline b) q) (estRisk P (wline (-b)) q) := by
  have hb' : |-b| < 2 := by rwa [abs_neg]
  set c := b^2/12
  have hc : 0 ≤ c := by positivity
  let φ (a : ℝ) (X : Fin n → ℝ) : ℝ := (min (seedLoss P (wline a) q X) (ENNReal.ofReal (2*c))).toReal
  have hfin (a : ℝ) (X : Fin n → ℝ) : min (seedLoss P (wline a) q X) (ENNReal.ofReal (2*c)) ≠ ⊤ :=
    ((min_le_right _ _).trans_lt ENNReal.ofReal_lt_top).ne
  have hm (a : ℝ) : Measurable (φ a) :=
    ((seedLoss_meas (wline_cont a).measurable hq).min measurable_const).ennreal_toReal
  have h0 (a X) : 0 ≤ φ a X := ENNReal.toReal_nonneg
  have h1 (a X) : φ a X ≤ 2*c := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (min_le_right (seedLoss P (wline a) q X) (ENNReal.ofReal (2*c)))
    rwa [ENNReal.toReal_ofReal (by positivity)] at this
  have h2 (X) : 2*c ≤ φ b X + φ (-b) X := by
    have h3 : ENNReal.ofReal (2*c) ≤ min (seedLoss P (wline b) q X) (ENNReal.ofReal (2*c)) +
        min (seedLoss P (wline (-b)) q X) (ENNReal.ofReal (2*c)) := by
      rcases le_total (seedLoss P (wline b) q X) (ENNReal.ofReal (2*c)) with h | h
      · rcases le_total (seedLoss P (wline (-b)) q X) (ENNReal.ofReal (2*c)) with h' | h'
        · rw [min_eq_left h, min_eq_left h']; exact seedLoss_add hq X
        · rw [min_eq_right h']; exact le_add_self
      · rw [min_eq_right h]; exact le_self_add
    have h4 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin b X, hfin (-b) X⟩) h3
    rwa [ENNReal.toReal_add (hfin b X) (hfin (-b) X), ENNReal.toReal_ofReal (by positivity)] at h4
  have hi (a : ℝ) : Integrable (φ a) (Measure.pi fun _ : Fin n => unif) :=
    Integrable.of_bound (hm a).aestronglyMeasurable (2*c) (ae_of_all _ fun X => by
      rw [Real.norm_of_nonneg (h0 a X)]; exact h1 a X)
  have h3 : 2*c ≤ ∫ X, φ b X ∂(Measure.pi fun _ : Fin n => unif) +
      ∫ X, φ (-b) X ∂(Measure.pi fun _ : Fin n => unif) := by
    rw [← integral_add (hi b) (hi (-b))]
    have := integral_mono (integrable_const (2*c)) ((hi b).add (hi (-b))) h2
    simpa using this
  have a1 := mean_ge hb (hm b) hη (h0 b) (h1 b)
  have a2 := mean_ge hb' (hm (-b)) hη (h0 (-b)) (h1 (-b))
  rw [neg_sq] at a2
  have r1 := estRisk_ge (P := P) hb hq (2*c)
  have r2 := estRisk_ge (P := P) hb' hq (2*c)
  set δ := ((1+b^2/12)^n - 1)/η + η
  rcases le_total (c*(1-δ)) (∫ X, φ b X ∂sampleLaw (wline b) n) with h | h
  · exact (ENNReal.ofReal_le_ofReal h).trans (r1.trans (le_max_left _ _))
  · refine (ENNReal.ofReal_le_ofReal ?_).trans (r2.trans (le_max_right _ _))
    change c*(1-δ) ≤ ∫ X, φ (-b) X ∂sampleLaw (wline (-b)) n
    change _ ≤ ∫ X, φ b X ∂sampleLaw (wline b) n at a1
    linarith

/-- The constant 1 has the risk b²/12. This is the histogram with one bin. -/
theorem one_risk {P : Measure Ω} [IsProbabilityMeasure P] (hb : |b| < 2) :
    estRisk (n := n) P (wline b) (fun _ _ _ => 1) = ENNReal.ofReal (b^2/12) := by
  have := (wline_h1 hb).prob
  have h : ∫⁻ x in Set.Ioc (0:ℝ) 1, ENNReal.ofReal ((1 - wline b x)^2) = ENNReal.ofReal (b^2/12) := by
    have hc : Continuous fun x => (1 - wline b x)^2 := by have := wline_cont b; fun_prop
    rw [← ofReal_integral_eq_lintegral_ofReal
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp (hc.intervalIntegrable 0 1))
      (ae_of_all _ fun x => by positivity), ← intervalIntegral.integral_of_le zero_le_one,
      ← wline_sq]
    simp only [sub_sq_comm]
  simp [estRisk, seedLoss, h]

end OracleCount.WeakTrend
