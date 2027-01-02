import SampleTree.Defs

/-! # Moving the mean of the noise

The law of θ + z has the density exp(⟨θ, z⟩ - |θ|²/2), for θ with finitely many coordinates. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal
noncomputable section
namespace SampleTree

variable {W : Finset Node} {θ a b : Coeff}

/-- The density of θ + z, where θ lives on W. -/
def dens (W : Finset Node) (θ z : Coeff) : ℝ := Real.exp (∑ I ∈ W, (θ I * z I - θ I ^ 2 / 2))

/-- The inner product over W. -/
def dot (W : Finset Node) (a b : Coeff) : ℝ := ∑ I ∈ W, a I * b I

@[fun_prop] lemma measurable_dens : Measurable (dens W θ) := by unfold dens; fun_prop
@[fun_prop] lemma measurable_dot : Measurable (dot W a) := by unfold dot; fun_prop
lemma dens_pos (z : Coeff) : 0 < dens W θ z := Real.exp_pos _

lemma tilt_one (t : ℝ) : (gaussianReal 0 1).withDensity (fun x => ENNReal.ofReal (Real.exp (t * x - t^2/2))) =
    gaussianReal t 1 := by
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero, gaussianReal_of_var_ne_zero _ one_ne_zero,
    ← withDensity_mul _ (measurable_gaussianPDF _ _) (by fun_prop)]
  congr 1
  ext x
  simp only [Pi.mul_apply, gaussianPDF, gaussianPDFReal]
  rw [← ENNReal.ofReal_mul (by positivity), mul_assoc, ← Real.exp_add]
  congr 3
  simp; ring

lemma withDensity_noise (hθ : ∀ I ∉ W, θ I = 0) :
    noise.withDensity (fun z => ENNReal.ofReal (dens W θ z)) = Measure.infinitePi fun I => gaussianReal (θ I) 1 := by
  classical
  refine Measure.eq_infinitePi _ fun s t ht => ?_
  have hm : MeasurableSet (Set.pi (s : Set Node) t) := .pi s.countable_toSet ht
  let h : Node → ℝ → ℝ≥0∞ := fun I x => (if I ∈ s then (t I).indicator 1 x else 1) *
    ENNReal.ofReal (Real.exp (θ I * x - θ I ^ 2 / 2))
  have hh : ∀ I, Measurable (h I) := fun I => by
    refine Measurable.mul ?_ (by fun_prop)
    split_ifs with hI
    · exact measurable_one.indicator (ht I hI)
    · fun_prop
  have hprod : ∀ z : Coeff, (Set.pi (s : Set Node) t).indicator (fun z => ENNReal.ofReal (dens W θ z)) z =
      ∏ I ∈ s ∪ W, h I (z I) := fun z => by
    simp only [h, Finset.prod_mul_distrib]
    have e1 : ENNReal.ofReal (dens W θ z) = ∏ I ∈ s ∪ W, ENNReal.ofReal (Real.exp (θ I * z I - θ I ^ 2 / 2)) := by
      rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ => (Real.exp_pos _).le, ← Real.exp_sum, dens]
      congr 2
      exact Finset.sum_subset Finset.subset_union_right fun I _ hI => by simp [hθ I hI]
    have e2 : (Set.pi (s : Set Node) t).indicator (1 : Coeff → ℝ≥0∞) z =
        ∏ I ∈ s ∪ W, (if I ∈ s then (t I).indicator 1 (z I) else 1) := by
      rw [Finset.prod_ite_mem, Finset.union_inter_cancel_left]
      by_cases hz : z ∈ Set.pi (s : Set Node) t
      · rw [Set.indicator_of_mem hz, Finset.prod_eq_one]; · rfl
        exact fun I hI => by rw [Set.indicator_of_mem (hz I hI)]; rfl
      · rw [Set.indicator_of_notMem hz]
        simp only [Set.mem_pi, not_forall] at hz
        obtain ⟨I, hI, hz⟩ := hz
        exact (Finset.prod_eq_zero hI (Set.indicator_of_notMem hz _)).symm
    rw [← e1, ← e2]
    by_cases hz : z ∈ Set.pi (s : Set Node) t <;> simp [hz]
  rw [withDensity_apply _ hm, ← lintegral_indicator hm, lintegral_congr hprod]
  have hi : iIndepFun (fun I (z : Coeff) => h I (z I)) noise := iIndepFun_infinitePi hh
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun _ _ hi fun I => (hh I).comp (measurable_pi_apply I)]
  have hI : ∀ I, ∫⁻ z : Coeff, h I (z I) ∂noise = if I ∈ s then gaussianReal (θ I) 1 (t I) else 1 := fun I => by
    have : ∫⁻ z : Coeff, h I (z I) ∂noise = ∫⁻ x, h I x ∂gaussianReal 0 1 := by
      rw [← Measure.infinitePi_map_eval (fun _ : Node => gaussianReal 0 1) I, lintegral_map (hh I) (by fun_prop)]; rfl
    rw [this]
    split_ifs with hs
    · rw [← tilt_one (θ I), withDensity_apply _ (ht I hs), ← lintegral_indicator (ht I hs)]
      refine lintegral_congr fun x => ?_
      by_cases hx : x ∈ t I <;> simp [h, hs, hx]
    · have := measure_univ (μ := gaussianReal (θ I) 1)
      rw [← tilt_one (θ I), withDensity_apply _ .univ, setLIntegral_univ] at this
      simpa [h, hs] using this
  rw [Finset.prod_congr rfl fun I _ => hI I, Finset.prod_ite_mem, Finset.union_inter_cancel_left]

lemma measurable_shift : Measurable fun (z : Coeff) I => θ I + z I := by fun_prop

/-- The law of θ + z has the density `dens`. -/
lemma map_shift (hθ : ∀ I ∉ W, θ I = 0) :
    noise.map (fun z I => θ I + z I) = noise.withDensity fun z => ENNReal.ofReal (dens W θ z) := by
  rw [withDensity_noise hθ, noise, Measure.infinitePi_map_pi (f := fun I x => θ I + x) _ (by fun_prop)]
  congr 1; ext1 I
  rw [gaussianReal_map_const_add, zero_add]

lemma shift_lintegral (hθ : ∀ I ∉ W, θ I = 0) {F : Coeff → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ z, F (fun I => θ I + z I) ∂noise = ∫⁻ z, ENNReal.ofReal (dens W θ z) * F z ∂noise := by
  rw [← lintegral_map (f := F) hF (by fun_prop : Measurable fun (z : Coeff) I => θ I + z I), map_shift hθ,
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hF]
  rfl

lemma shift_integrable (hθ : ∀ I ∉ W, θ I = 0) {F : Coeff → ℝ} (hF : Measurable F)
    (hi : Integrable (fun z => F fun I => θ I + z I) noise) : Integrable (fun z => dens W θ z * F z) noise := by
  have h : Integrable F (noise.map fun z I => θ I + z I) :=
    (integrable_map_measure hF.aestronglyMeasurable measurable_shift.aemeasurable).2 hi
  rw [map_shift hθ, integrable_withDensity_iff_integrable_smul' (by fun_prop) (by simp)] at h
  simpa [ENNReal.toReal_ofReal (dens_pos _).le] using h

lemma shift_integral (hθ : ∀ I ∉ W, θ I = 0) {F : Coeff → ℝ} (hF : Measurable F) :
    ∫ z, dens W θ z * F z ∂noise = ∫ z, F (fun I => θ I + z I) ∂noise := by
  rw [← integral_map (by fun_prop : Measurable fun (z : Coeff) I => θ I + z I).aemeasurable hF.aestronglyMeasurable,
    map_shift hθ, integral_withDensity_eq_integral_toReal_smul (by fun_prop) (by simp)]
  simp [ENNReal.toReal_ofReal (dens_pos _).le]

lemma integrable_dens (hθ : ∀ I ∉ W, θ I = 0) : Integrable (dens W θ) noise := by
  simpa using shift_integrable hθ (F := fun _ => 1) (by fun_prop) (integrable_const _)

lemma integral_dens (hθ : ∀ I ∉ W, θ I = 0) : ∫ z, dens W θ z ∂noise = 1 := by
  simpa using shift_integral hθ (F := fun _ => 1) (by fun_prop)

lemma dens_mul (z : Coeff) : dens W a z * dens W b z = Real.exp (dot W a b) * dens W (fun I => a I + b I) z := by
  simp only [dens, dot, ← Real.exp_add, ← Finset.sum_add_distrib]
  congr 1; exact Finset.sum_congr rfl fun I _ => by ring

lemma integrable_dens_mul (ha : ∀ I ∉ W, a I = 0) (hb : ∀ I ∉ W, b I = 0) :
    Integrable (fun z => dens W a z * dens W b z) noise := by
  simp only [dens_mul]
  exact (integrable_dens fun I hI => by simp [ha I hI, hb I hI]).const_mul _

lemma integral_dens_mul (ha : ∀ I ∉ W, a I = 0) (hb : ∀ I ∉ W, b I = 0) :
    ∫ z, dens W a z * dens W b z ∂noise = Real.exp (dot W a b) := by
  simp only [dens_mul]
  rw [integral_const_mul, integral_dens fun I hI => by simp [ha I hI, hb I hI], mul_one]

lemma integrable_coord (I : Node) : Integrable (fun z : Coeff => z I) noise := by
  have h : Integrable (fun x : ℝ => x) ((noise).map fun z : Coeff => z I) := by
    rw [noise, Measure.infinitePi_map_eval (fun _ : Node => gaussianReal 0 1) I]
    exact memLp_one_iff_integrable.1 (memLp_id_gaussianReal' 1 (by simp))
  exact h.comp_measurable (measurable_pi_apply I)

lemma integral_coord (I : Node) : ∫ z : Coeff, z I ∂noise = 0 := by
  have h : ∫ x : ℝ, x ∂((noise).map fun z : Coeff => z I) = 0 := by
    rw [noise, Measure.infinitePi_map_eval (fun _ : Node => gaussianReal 0 1) I, integral_id_gaussianReal]
  have hm : Measurable fun z : Coeff => z I := measurable_pi_apply I
  rw [← h, integral_map hm.aemeasurable (by fun_prop)]

lemma integrable_dens_dot (ha : ∀ I ∉ W, a I = 0) : Integrable (fun z => dens W a z * dot W b z) noise := by
  refine shift_integrable ha (by fun_prop) ?_
  unfold dot
  exact integrable_finsetSum _ fun I _ => ((integrable_const _).add (integrable_coord I)).const_mul _

lemma integral_dens_dot (ha : ∀ I ∉ W, a I = 0) : ∫ z, dens W a z * dot W b z ∂noise = dot W b a := by
  rw [shift_integral ha (by fun_prop)]
  simp only [dot]
  have hi : ∀ I, Integrable (fun z : Coeff => a I + z I) noise := fun I => (integrable_const _).add (integrable_coord I)
  rw [integral_finsetSum _ fun I _ => (hi I).const_mul _]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [integral_const_mul, integral_add (integrable_const _) (integrable_coord I), integral_coord]
  simp

end SampleTree
