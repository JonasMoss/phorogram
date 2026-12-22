module

public import Count.FieldIndep

/-! Independence of count fields via the characteristic functions
of arbitrary finite families of finite restrictions. -/

open MeasureTheory ProbabilityTheory Complex WithLp
open scoped RealInnerProductSpace
noncomputable section
@[expose] public section
namespace OracleCount

theorem iindep_counts_of_char {Ω ι κ : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ι → κ → Ω → ℕ}
    (hx : ∀ i j, Measurable (X i j))
    (h : ∀ (a : Finset ι) (s : ↥a → Finset κ) (t : (i : ↥a) → ↥(s i) → ℝ),
      (∫ w, exp (↑(∑ i : ↥a, ∑ j : ↥(s i), (X i j w:ℝ) * t i j) * I) ∂P) =
        ∏ i : ↥a, (∫ w, exp (↑(∑ j : ↥(s i), (X i j w:ℝ) * t i j) * I) ∂P)) :
    iIndepFun (fun i w j => X i j w) P := by
  classical
  refine iIndepFun.iIndepFun_process hx fun a s => ?_
  let U : (i : ↥a) → Ω → EuclideanSpace ℝ ↥(s i) :=
    fun i w => toLp 2 fun j => (X i j w : ℝ)
  have hcast : Measurable (fun n : ℕ => (n:ℝ)) := measurable_of_countable _
  have hu (i : ↥a) : Measurable (U i) :=
    (MeasurableEquiv.toLp 2 (↥(s i) → ℝ)).measurable.comp
      (Measurable.of_eval fun j => hcast.comp (hx i j))
  have hi : iIndepFun U P := by
    refine (iIndepFun_iff_charFun_pi (fun i => (hu i).aemeasurable)).mpr fun t => ?_
    rw [charFun_apply, integral_map (by fun_prop) (by fun_prop)]
    simp only [PiLp.inner_apply, Real.inner_apply]
    refine (h a s (fun i => (t i).ofLp)).trans ?_
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [charFun_apply, integral_map (hu i).aemeasurable (by fun_prop)]
    simp only [PiLp.inner_apply, Real.inner_apply]
    rfl
  let F := fun (i : ↥a) (v : EuclideanSpace ℝ ↥(s i)) (j : ↥(s i)) => ⌊v j⌋₊
  have hf (i : ↥a) : Measurable (F i) :=
    Measurable.of_eval fun j => ((measurable_pi_apply j).comp
      (MeasurableEquiv.toLp 2 (↥(s i) → ℝ)).symm.measurable).nat_floor
  simpa [Function.comp_def, F, U] using hi.comp F hf

end OracleCount
