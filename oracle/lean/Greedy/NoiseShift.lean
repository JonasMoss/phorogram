import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.Independence.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

/-!
# One normal coordinate

Two facts about a standard normal Z that is independent of everything else in an event.
`shift_prob`: moving Z by at most one changes the probability by a factor e^A at most, up to a normal
tail at A. `inner_prob`: if the event only gets easier when Z falls, asking for |Z| ≤ c as well costs
at least the factor 1 - P(Z < -c). Both are used for Brownian motion near a chosen cut.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
noncomputable section
namespace GrownNoise

/-- The standard normal law. -/
abbrev γ : Measure ℝ := gaussianReal 0 1

theorem lower_tail' {b : ℝ} (hb : 0 ≤ b) : γ.real (Iic (-b)) ≤ Real.exp (-b^2/2) := by
  have h : HasSubgaussianMGF (fun x : ℝ => -x) 1 γ := by
    have h1 : HasSubgaussianMGF (fun x : ℝ => x) 1 γ :=
      { integrable_exp_mul := fun t => integrable_exp_mul_gaussianReal t
        mgf_le := fun t => by rw [mgf_fun_id_gaussianReal]; simp }
    exact h1.neg
  refine (measureReal_mono (s₂ := {x : ℝ | b ≤ -x}) (fun x hx => ?_) (measure_ne_top _ _)).trans
    ((h.measure_ge_le hb).trans (le_of_eq (by simp)))
  simp only [mem_Iic] at hx
  change b ≤ -x
  linarith

theorem lower_tail {b : ℝ} (hb : 0 ≤ b) : γ.real (Iio (-b)) ≤ Real.exp (-b^2/2) :=
  (measureReal_mono Iio_subset_Iic_self).trans (lower_tail' hb)

theorem abs_tail {b : ℝ} (hb : 0 ≤ b) : γ.real {x | b ≤ |x|} ≤ 2 * Real.exp (-b^2/2) := by
  have e : {x : ℝ | b ≤ |x|} = Iic (-b) ∪ (fun x => -x) ⁻¹' Iic (-b) := by
    ext x
    simp only [mem_ofPred_eq, mem_union, mem_Iic, mem_preimage, le_abs, neg_le_neg_iff]
    constructor <;> rintro (h | h)
    · exact .inr h
    · exact .inl (by linarith)
    · exact .inr (by linarith)
    · exact .inl h
  have h2 : γ.real ((fun x => -x) ⁻¹' Iic (-b)) = γ.real (Iic (-b)) := by
    have h3 : γ.map (fun x => -x) = γ := by simpa using gaussianReal_map_neg (μ := 0) (v := 1)
    conv_rhs => rw [← h3]
    rw [Measure.real, Measure.real, Measure.map_apply measurable_neg measurableSet_Iic]
  rw [e]
  refine (measureReal_union_le _ _).trans ?_
  rw [h2]
  linarith [lower_tail' hb]

/-- The density of γ is below 1/2. -/
theorem small_ball {r : ℝ} (hr : 0 ≤ r) : γ.real {x | |x| < r} ≤ r := by
  have e : {x : ℝ | |x| < r} = Ioo (-r) r := by ext x; simp [abs_lt]
  have hp : (√(2*Real.pi))⁻¹ ≤ 1/2 := by
    rw [inv_le_comm₀ (by positivity) (by norm_num)]
    refine Real.le_sqrt_of_sq_le ?_
    have := Real.pi_gt_three
    norm_num; linarith
  have h : ∫ x in Ioo (-r) r, gaussianPDFReal 0 1 x ≤ ∫ x in Ioo (-r) r, (1/2:ℝ) := by
    refine setIntegral_mono_on (integrable_gaussianPDFReal _ _).integrableOn
      (integrableOn_const (measure_Ioo_lt_top.ne)) measurableSet_Ioo fun x _ => ?_
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one]
    refine (mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr ?_)).trans hp
    have := sq_nonneg (x-0)
    linarith
  rw [setIntegral_const, Real.volume_real_Ioo_of_le (by linarith)] at h
  rw [e, Measure.real, gaussianReal_apply_eq_integral _ one_ne_zero, ENNReal.toReal_ofReal
    (integral_nonneg fun _ => gaussianPDFReal_nonneg _ _ _)]
  refine h.trans (le_of_eq ?_)
  rw [smul_eq_mul]; ring

/-- The density of the shifted law against the original one. -/
theorem shift_law {E : Set ℝ} (hE : MeasurableSet E) {s A : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (hA : 0 ≤ A) :
    γ {x | x - s ∈ E} ≤ ENNReal.ofReal (Real.exp A) * γ E + γ (Iio (1 - A)) := by
  have h1 : γ.map (fun x => x - s) = gaussianReal (-s) 1 := by
    have := gaussianReal_map_sub_const (μ := 0) (v := 1) s
    simpa using this
  have e : γ {x | x - s ∈ E} = gaussianReal (-s) 1 E := by
    rw [← h1, Measure.map_apply (by fun_prop) hE]; rfl
  have hsub : E ⊆ (E ∩ Ici (-A)) ∪ Iio (-A) := fun x hx => by
    rcases le_or_gt (-A) x with h | h
    · exact .inl ⟨hx, h⟩
    · exact .inr h
  have h2 : gaussianReal (-s) 1 (Iio (-A)) ≤ γ (Iio (1 - A)) := by
    rw [← h1, Measure.map_apply (by fun_prop) measurableSet_Iio]
    refine measure_mono fun x hx => ?_
    simp only [mem_preimage, mem_Iio] at hx ⊢
    linarith
  have h3 : gaussianReal (-s) 1 (E ∩ Ici (-A)) ≤ ENNReal.ofReal (Real.exp A) * γ E := by
    rw [gaussianReal_apply _ one_ne_zero, gaussianReal_apply _ one_ne_zero,
      ← lintegral_const_mul _ (measurable_gaussianPDF 0 1)]
    refine (setLIntegral_mono' (hE.inter measurableSet_Ici) fun x hx => ?_).trans
      (lintegral_mono_set inter_subset_left)
    have hx' : -A ≤ x := hx.2
    simp only [gaussianPDF]
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [gaussianPDFReal]
    rw [mul_left_comm, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    simp only [NNReal.coe_one]
    nlinarith [mul_nonneg hs (by linarith : 0 ≤ x + A), mul_nonneg hA (sub_nonneg.mpr hs1),
      sq_nonneg s]
  rw [e]
  exact (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add h3 h2))

/-- A set that contains everything below each of its points gives little to the middle. -/
theorem inner_law {S : Set ℝ} (hS : IsLowerSet S) {c : ℝ} :
    γ (S ∩ Icc (-c) c) ≤ (1 - γ (Iio (-c))) * γ S := by
  by_cases h : ∃ x ∈ S, -c ≤ x
  · obtain ⟨x, hx, hc⟩ := h
    have h1 : Iio (-c) ⊆ S := fun y hy => hS ((le_of_lt hy).trans hc) hx
    have h2 : S ∩ Icc (-c) c ⊆ S \ Iio (-c) := fun y hy => ⟨hy.1, not_lt.mpr hy.2.1⟩
    refine (measure_mono h2).trans ?_
    rw [measure_sdiff h1 measurableSet_Iio.nullMeasurableSet (measure_ne_top _ _),
      ENNReal.sub_mul fun _ _ => measure_ne_top _ _, one_mul]
    exact tsub_le_tsub_left (mul_le_of_le_one_right zero_le prob_le_one) _
  · push Not at h
    have : S ∩ Icc (-c) c = ∅ := by
      ext y; simp only [mem_inter_iff, mem_Icc, mem_empty_iff_false, iff_false]
      exact fun hy => (h y hy.1).not_ge hy.2.1
    rw [this, measure_empty]; exact zero_le

variable {Ω G : Type*} [MeasurableSpace Ω] [MeasurableSpace G] {P : Measure Ω}
  [IsProbabilityMeasure P] {Z : Ω → ℝ} {Y : Ω → G}

theorem indep_prob (hZ : AEMeasurable Z P) (hY : AEMeasurable Y P) (hl : P.map Z = γ)
    (hi : IndepFun Z Y P) {A : Set (ℝ × G)} (hA : MeasurableSet A) :
    P {ω | (Z ω, Y ω) ∈ A} = ∫⁻ y, γ {z | (z, y) ∈ A} ∂P.map Y := by
  have h := (indepFun_iff_map_prod_eq_prod_map_map hZ hY).mp hi
  rw [hl] at h
  have : IsProbabilityMeasure (P.map Y) := (Measure.isProbabilityMeasure_map_iff hY).mpr inferInstance
  have e : P {ω | (Z ω, Y ω) ∈ A} = P.map (fun ω => (Z ω, Y ω)) A := by
    rw [Measure.map_apply_of_aemeasurable (hZ.prodMk hY) hA]; rfl
  rw [e, h, Measure.prod_apply_symm hA]
  rfl

/-- Moving an independent standard normal coordinate by s ≤ 1. -/
theorem shift_prob (hZ : AEMeasurable Z P) (hY : AEMeasurable Y P) (hl : P.map Z = γ)
    (hi : IndepFun Z Y P) {A : Set (ℝ × G)} (hA : MeasurableSet A) {s a : ℝ} (hs : 0 ≤ s)
    (hs1 : s ≤ 1) (ha : 1 ≤ a) :
    P.real {ω | (Z ω - s, Y ω) ∈ A} ≤
      Real.exp a * P.real {ω | (Z ω, Y ω) ∈ A} + Real.exp (-(a-1)^2/2) := by
  have hA' : MeasurableSet {p : ℝ × G | (p.1 - s, p.2) ∈ A} :=
    (show Measurable fun p : ℝ × G => (p.1 - s, p.2) by fun_prop) hA
  have : IsProbabilityMeasure (P.map Y) := (Measure.isProbabilityMeasure_map_iff hY).mpr inferInstance
  have h1 := indep_prob hZ hY hl hi hA'
  have h2 := indep_prob hZ hY hl hi hA
  have h3 : P {ω | (Z ω - s, Y ω) ∈ A} ≤
      ENNReal.ofReal (Real.exp a) * P {ω | (Z ω, Y ω) ∈ A} + γ (Iio (1 - a)) := by
    rw [h2]
    refine (le_of_eq h1).trans ?_
    have hm : Measurable fun y => γ {z | (z, y) ∈ A} := measurable_measure_prodMk_right hA
    rw [← lintegral_const_mul _ hm]
    refine (lintegral_mono fun y => shift_law (E := {z | (z, y) ∈ A})
      ((show Measurable fun z : ℝ => (z, y) by fun_prop) hA) hs hs1 (by linarith)).trans ?_
    rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
  have h4 := lower_tail (b := a - 1) (by linarith)
  rw [neg_sub] at h4
  have h5 := ENNReal.toReal_mono (by finiteness) h3
  rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.exp_pos _).le] at h5
  exact h5.trans (add_le_add_right h4 _)

/-- If A gets easier when the independent normal coordinate Z falls, few of its outcomes have
|Z| ≤ c. -/
theorem inner_prob (hZ : AEMeasurable Z P) (hY : AEMeasurable Y P) (hl : P.map Z = γ)
    (hi : IndepFun Z Y P) {A : Set (ℝ × G)} (hA : MeasurableSet A)
    (hlow : ∀ y, IsLowerSet {z | (z, y) ∈ A}) (c : ℝ) :
    P.real {ω | (Z ω, Y ω) ∈ A ∧ |Z ω| ≤ c} ≤
      (1 - γ.real (Iio (-c))) * P.real {ω | (Z ω, Y ω) ∈ A} := by
  have hA' : MeasurableSet {p : ℝ × G | p ∈ A ∧ |p.1| ≤ c} :=
    hA.inter (measurableSet_le (f := fun p : ℝ × G => |p.1|) (by fun_prop) measurable_const)
  have h1 := indep_prob hZ hY hl hi hA'
  have h2 := indep_prob hZ hY hl hi hA
  have h3 : P {ω | (Z ω, Y ω) ∈ A ∧ |Z ω| ≤ c} ≤
      (1 - γ (Iio (-c))) * P {ω | (Z ω, Y ω) ∈ A} := by
    rw [h2]
    refine (le_of_eq h1).trans ?_
    have hm : Measurable fun y => γ {z | (z, y) ∈ A} := measurable_measure_prodMk_right hA
    rw [← lintegral_const_mul _ hm]
    refine lintegral_mono fun y => le_trans (le_of_eq ?_) (inner_law (hlow y))
    congr 1; ext z
    simp only [mem_ofPred_eq, mem_inter_iff, mem_Icc, abs_le]
  have h5 := ENNReal.toReal_mono (by finiteness) h3
  rwa [ENNReal.toReal_mul, ENNReal.toReal_sub_of_le prob_le_one (by finiteness),
    ENNReal.toReal_one] at h5

/-- A lower bound for the normal tail. -/
theorem tail_lower : ∃ p : ℝ, 0 < p ∧ ∀ c : ℝ, 0 ≤ c → p * Real.exp (-c^2) ≤ γ.real (Iio (-c)) := by
  refine ⟨(√(2*Real.pi))⁻¹ * Real.exp (-1), by positivity, fun c hc => ?_⟩
  have h : ∫ x in Ioo (-c-1) (-c), (√(2*Real.pi))⁻¹ * Real.exp (-1) * Real.exp (-c^2) ≤
      ∫ x in Ioo (-c-1) (-c), gaussianPDFReal 0 1 x := by
    refine setIntegral_mono_on (integrableOn_const (measure_Ioo_lt_top.ne))
      (integrable_gaussianPDFReal _ _).integrableOn measurableSet_Ioo fun x hx => ?_
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one]
    rw [mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    nlinarith [hx.1, hx.2, sq_nonneg (c-1)]
  rw [setIntegral_const, Real.volume_real_Ioo_of_le (by linarith)] at h
  have h2 : ∫ x in Ioo (-c-1) (-c), gaussianPDFReal 0 1 x = γ.real (Ioo (-c-1) (-c)) := by
    rw [Measure.real, gaussianReal_apply_eq_integral _ one_ne_zero, ENNReal.toReal_ofReal]
    exact integral_nonneg fun _ => gaussianPDFReal_nonneg _ _ _
  rw [h2] at h
  refine le_trans (le_of_eq ?_) (h.trans (measureReal_mono Ioo_subset_Iio_self))
  rw [smul_eq_mul]; ring

end GrownNoise
