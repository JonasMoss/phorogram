module

public import RegularSecond.Maxima.Gradient

/-! # A standard normal vector under a diagonal scaling

The image of a set under $g\mapsto(e^{sl_k}g_k)$ keeps a fraction $e^{-x}$ of the probability if
$\frac12\sum(e^{2sl_k}-1)g_k^2-s\sum l_k\le x$ on the set. -/

open MeasureTheory ProbabilityTheory Real Set Matrix
open scoped BigOperators ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Gap

variable {κ : Type*} [Fintype κ]

theorem lintegral_prod_pi {μ : Measure ℝ} [IsProbabilityMeasure μ] {g : κ → ℝ → ℝ≥0∞}
    (hg : ∀ i, Measurable (g i)) :
    ∫⁻ x, ∏ i, g i (x i) ∂(Measure.pi fun _ : κ => μ) = ∏ i, ∫⁻ x, g i x ∂μ := by
  have h1 : iIndepFun (fun i (x : κ → ℝ) => g i (x i)) (Measure.pi fun _ : κ => μ) :=
    iIndepFun_pi (μ := fun _ : κ => μ) (X := g) fun i => (hg i).aemeasurable
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun _ _ h1
    fun i => (hg i).comp (measurable_pi_apply i)]
  exact Finset.prod_congr rfl fun i _ =>
    (measurePreserving_eval (fun _ : κ => μ) i).lintegral_comp (hg i)

/-- $(2\pi)^{d/2}e^{|g|^2/2}$, the density of Lebesgue measure with respect to the normal law. -/
def invDens (g : κ → ℝ) : ℝ≥0∞ := ∏ k, (gaussianPDF 0 1 (g k))⁻¹

theorem measurable_invDens : Measurable (invDens : (κ → ℝ) → ℝ≥0∞) :=
  Finset.measurable_fun_prod _ fun k _ =>
    ((measurable_gaussianPDF 0 1).comp (measurable_pi_apply k)).inv

theorem volume_eq : (volume : Measure (κ → ℝ)) = (normalLaw κ).withDensity invDens := by
  have hm : Measurable fun x => (gaussianPDF 0 1 x)⁻¹ := (measurable_gaussianPDF 0 1).inv
  refine Measure.pi_eq fun S hS => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hS), ← lintegral_indicator (.univ_pi hS)]
  have h1 (x : κ → ℝ) : (univ.pi S).indicator invDens x =
      ∏ l, (S l).indicator (fun x => (gaussianPDF 0 1 x)⁻¹) (x l) := by
    by_cases hx : x ∈ univ.pi S
    · rw [indicator_of_mem hx]
      exact Finset.prod_congr rfl fun l _ =>
        (indicator_of_mem (hx l trivial) (fun x => (gaussianPDF 0 1 x)⁻¹)).symm
    · rw [indicator_of_notMem hx]
      simp only [mem_univ_pi, not_forall] at hx
      obtain ⟨l, hl⟩ := hx
      exact (Finset.prod_eq_zero (Finset.mem_univ l) (indicator_of_notMem hl _)).symm
  simp only [h1]
  rw [normalLaw, lintegral_prod_pi fun l => hm.indicator (hS l)]
  refine Finset.prod_congr rfl fun l _ => ?_
  rw [lintegral_indicator (hS l), gaussianReal_of_var_ne_zero _ one_ne_zero,
    setLIntegral_withDensity_eq_setLIntegral_mul _ (measurable_gaussianPDF 0 1) hm (hS l)]
  have (x : ℝ) : (gaussianPDF 0 1 * fun x => (gaussianPDF 0 1 x)⁻¹) x = 1 :=
    ENNReal.mul_inv_cancel (gaussianPDF_pos _ one_ne_zero _).ne' (by simp [gaussianPDF])
  simp [this]

/-- The density. -/
def dens (g : κ → ℝ) : ℝ≥0∞ := ∏ k, gaussianPDF 0 1 (g k)

theorem normal_eq : normalLaw κ = (volume : Measure (κ → ℝ)).withDensity dens := by
  have h : (dens : (κ → ℝ) → ℝ≥0∞) = invDens⁻¹ := by
    funext g
    rw [Pi.inv_apply, invDens, ENNReal.prod_inv_distrib]
    · simp [dens]
    · intro i _ j _ _
      exact Or.inl (ENNReal.inv_ne_zero.2 (by simp [gaussianPDF]))
  rw [volume_eq, h, show (invDens⁻¹ : (κ → ℝ) → ℝ≥0∞) = fun x => (invDens x)⁻¹ from rfl,
    withDensity_inv_same measurable_invDens]
  · exact ae_of_all _ fun g => Finset.prod_ne_zero_iff.2 fun k _ =>
      ENNReal.inv_ne_zero.2 (by simp [gaussianPDF])
  · exact ae_of_all _ fun g => ENNReal.prod_ne_top fun k _ =>
      ENNReal.inv_ne_top.2 (gaussianPDF_pos _ one_ne_zero _).ne'

theorem measurable_dens : Measurable (dens : (κ → ℝ) → ℝ≥0∞) :=
  Finset.measurable_fun_prod _ fun k _ => (measurable_gaussianPDF 0 1).comp (measurable_pi_apply k)

theorem dens_scale (d g : κ → ℝ) : dens (fun k => d k * g k) =
    dens g * ENNReal.ofReal (exp (-(1 / 2 * ∑ k, ((d k * g k) ^ 2 - g k ^ 2)))) := by
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib, exp_sum,
    ENNReal.ofReal_prod_of_nonneg fun _ _ => (exp_pos _).le, dens, dens, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [gaussianPDF, gaussianPDF, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
  congr 1
  simp only [gaussianPDFReal]
  rw [mul_assoc (√_)⁻¹, ← exp_add]
  congr 2
  push_cast; ring

/-- **The scaling keeps a fraction $e^{-x}$ of the probability.** -/
theorem scale_push (l : κ → ℝ) (s : ℝ) {E : Set (κ → ℝ)} (hE : MeasurableSet E) {x : ℝ}
    (h : ∀ g ∈ E, 1 / 2 * ∑ k, ((exp (s * l k) * g k) ^ 2 - g k ^ 2) - s * ∑ k, l k ≤ x) :
    ENNReal.ofReal (exp (-x)) * normalLaw κ E ≤
      normalLaw κ {g | (fun k => exp (-(s * l k)) * g k) ∈ E} := by
  classical
  let T : (κ → ℝ) → κ → ℝ := fun g k => exp (-(s * l k)) * g k
  have hT : Measurable T := by fun_prop
  have hdet : det (diagonal fun k => exp (-(s * l k))) = exp (-(s * ∑ k, l k)) := by
    rw [det_diagonal, ← exp_sum, Finset.mul_sum, Finset.sum_neg_distrib]
  have hv := Real.smul_map_diagonal_volume_pi (D := fun k => exp (-(s * l k)))
    (by rw [hdet]; exact (exp_pos _).ne')
  have hTe : ((diagonal fun k => exp (-(s * l k))).mulVecLin : (κ → ℝ) → κ → ℝ) = T := by
    funext g k; simp [T, mulVec_diagonal]
  rw [hTe, hdet, abs_of_pos (exp_pos _)] at hv
  let D : (κ → ℝ) → κ → ℝ := fun g k => exp (s * l k) * g k
  have hD : Measurable D := by fun_prop
  have hDT (g : κ → ℝ) : D (T g) = g := by
    funext k; simp only [D, T]
    rw [← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul]
  have hm : Measurable (E.indicator fun g => dens (D g)) :=
    (measurable_dens.comp hD).indicator hE
  have e1 : normalLaw κ {g | T g ∈ E} = ∫⁻ g, E.indicator (fun g => dens (D g)) g
      ∂(Measure.map T volume) := by
    change normalLaw κ (T ⁻¹' E) = _
    rw [normal_eq, withDensity_apply _ (hT hE), lintegral_map hm hT, ← lintegral_indicator (hT hE)]
    refine lintegral_congr fun g => ?_
    by_cases hg : T g ∈ E
    · rw [indicator_of_mem (show g ∈ T ⁻¹' E from hg), indicator_of_mem hg, hDT]
    · rw [indicator_of_notMem (show g ∉ T ⁻¹' E from hg), indicator_of_notMem hg]
  have e2 : ENNReal.ofReal (exp (-(s * ∑ k, l k))) * normalLaw κ {g | T g ∈ E} =
      ∫⁻ g in E, dens (D g) := by
    rw [e1, ← smul_eq_mul, ← lintegral_smul_measure, hv, lintegral_indicator hE]
  have e3 : ENNReal.ofReal (exp (-(s * ∑ k, l k))) *
      (ENNReal.ofReal (exp (-x)) * normalLaw κ E) ≤ ∫⁻ g in E, dens (D g) := by
    rw [normal_eq, withDensity_apply _ hE, ← mul_assoc, ← ENNReal.ofReal_mul (exp_pos _).le,
      ← lintegral_const_mul _ measurable_dens]
    refine setLIntegral_mono (measurable_dens.comp hD) fun g hg => ?_
    rw [show D g = fun k => exp (s * l k) * g k from rfl, dens_scale, mul_comm (dens g), ← exp_add]
    gcongr
    linarith [h g hg]
  rw [← e2] at e3
  exact (ENNReal.mul_le_mul_iff_right (by simp [exp_pos]) ENNReal.ofReal_ne_top).1 e3

end OracleCount.RegularSecond.Gap
