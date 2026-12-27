module

public import HaarRisk.KnotBase
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Tactic

/-! Coordinate resampling for Gaussian split selection, knot-stein.md. -/
noncomputable section
@[expose] public section
namespace OracleCount.Knot

open MeasureTheory ProbabilityTheory Set

abbrev law (ι : Type) [Fintype ι] := Measure.pi fun _ : ι => gaussianReal 0 1

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Replacing one noise coordinate by a fresh Gaussian preserves the joint law. -/
theorem refresh (i : ι) : MeasurePreserving
    (fun x : (ι → ℝ) × ℝ => Function.update x.1 i x.2)
    ((law ι).prod (gaussianReal 0 1)) (law ι) := by
  have hm : Measurable (fun x : (ι → ℝ) × ℝ => Function.update x.1 i x.2) := by
    refine Measurable.of_eval fun j => ?_
    by_cases h : j = i
    · simp only [h, Function.update_self]; exact measurable_snd
    · simp only [Function.update_of_ne h]; fun_prop
  refine ⟨hm, (Measure.pi_eq ?_).symm⟩
  intro s hs
  let t (j : ι) := if j = i then (univ : Set ℝ) else s j
  have he : (fun x : (ι → ℝ) × ℝ => Function.update x.1 i x.2) ⁻¹' (univ.pi s) =
      univ.pi t ×ˢ s i := by
    ext ⟨z,y⟩
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_prod]
    constructor
    · intro h
      refine ⟨fun j => ?_, by simpa using h i⟩
      by_cases hji : j = i
      · simp [t, hji]
      · simpa [t, hji] using h j
    · rintro ⟨h, hi⟩ j
      by_cases hji : j = i
      · subst j; simpa using hi
      · simpa [t, hji] using h j
  rw [Measure.map_apply hm (MeasurableSet.pi (Set.countable_univ) (fun j _ => hs j)),
    he, Measure.prod_prod, law, Measure.pi_pi]
  have hi : i ∈ Finset.univ := Finset.mem_univ _
  rw [← Finset.prod_erase_mul _ (fun j => gaussianReal 0 1 (t j)) hi,
    ← Finset.prod_erase_mul _ (fun j => gaussianReal 0 1 (s j)) hi]
  simp only [t, ite_eq_left rfl, measure_univ, mul_one]
  congr 1
  exact Finset.prod_congr rfl fun j hj => by rw [ite_eq_right (Finset.mem_erase.mp hj).1]

theorem slice_integral (i : ι) {f : (ι → ℝ) → ℝ} (hf : Integrable f (law ι)) :
    (∫ z, f z ∂law ι) =
      ∫ z, ∫ x, f (Function.update z i x) ∂gaussianReal 0 1 ∂law ι := by
  have h := refresh i
  have hm := h.integrable_comp_of_integrable hf
  refine Eq.trans ?_ (integral_prod _ hm)
  have he := integral_map h.measurable.aemeasurable (f := f) (by rw [h.map_eq]; exact hf.1)
  rw [h.map_eq] at he
  exact he

theorem slice_ae (i : ι) {p : (ι → ℝ) → Prop}
    (hp : MeasurableSet {z | p z})
    (h : ∀ z, ∀ᵐ x ∂gaussianReal 0 1, p (Function.update z i x)) :
    ∀ᵐ z ∂law ι, p z := by
  have hm := refresh i
  rw [← hm.map_eq, ae_map_iff hm.measurable.aemeasurable hp,
    Measure.ae_prod_iff_ae_ae (p := fun x : (ι → ℝ) × ℝ => p (Function.update x.1 i x.2)) (hm.measurable hp)]
  exact Filter.Eventually.of_forall h

theorem no_boundary (μ t : ℝ) : ∀ᵐ x ∂gaussianReal 0 1, (μ+x)^2 ≠ t := by
  have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  have h (a : ℝ) : ∀ᵐ x ∂gaussianReal 0 1, x ≠ a := by
    rw [ae_iff]
    simp
  filter_upwards [h (Real.sqrt t - μ), h (-Real.sqrt t - μ)] with x hx hy
  intro e
  rw [← e, Real.sqrt_sq_eq_abs] at hx hy
  rcases le_total 0 (μ+x) with h|h
  · rw [abs_of_nonneg h] at hx
    exact hx (by ring)
  · rw [abs_of_nonpos h] at hy
    exact hy (by ring)

omit [DecidableEq ι] in
theorem coordinate_int (i : ι) : Integrable (fun z : ι → ℝ => z i ^ 2) (law ι) := by
  have h : MemLp id 2 (gaussianReal 0 1) := by
    simpa using (memLp_id_gaussianReal (μ := 0) (v := 1) 2)
  exact (measurePreserving_eval (fun _ : ι => gaussianReal 0 1) i).integrable_comp_of_integrable
    h.integrable_sq

end OracleCount.Knot
