module

public import Count.Mixture
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.Probability.Independence.Process.Basic

/-! Independence of an arbitrary count field and one count from the
characteristic functions of the finite restrictions. -/

open MeasureTheory ProbabilityTheory Complex WithLp
open scoped RealInnerProductSpace
noncomputable section
@[expose] public section
namespace OracleCount

theorem indep_counts_of_char {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ι → Ω → ℕ} {Y : Ω → ℕ}
    (hx : ∀ i, Measurable (X i)) (hy : Measurable Y)
    (h : ∀ (s : Finset ι) (t : ↥s → ℝ) (u : ℝ),
      (∫ w, exp (↑((∑ i : ↥s, (X i w:ℝ) * t i) + (Y w:ℝ) * u) * I) ∂P) =
      (∫ w, exp (↑(∑ i : ↥s, (X i w:ℝ) * t i) * I) ∂P) *
      (∫ w, exp (↑((Y w:ℝ) * u) * I) ∂P)) :
    IndepFun (fun w i => X i w) Y P := by
  refine IndepFun.process_indepFun hx hy fun s => ?_
  let U : Ω → EuclideanSpace ℝ ↥s := fun w => toLp 2 fun i => (X i w:ℝ)
  let V : Ω → ℝ := fun w => (Y w:ℝ)
  have hcast : Measurable (fun n : ℕ => (n:ℝ)) := measurable_of_countable _
  have hu : Measurable U := (MeasurableEquiv.toLp 2 (↥s → ℝ)).measurable.comp
    (Measurable.of_eval fun i => hcast.comp (hx i))
  have hv : Measurable V := hcast.comp hy
  have hi : IndepFun U V P := by
    refine (indepFun_iff_charFun_prod hu.aemeasurable hv.aemeasurable).mpr fun t => ?_
    rw [charFun_apply, charFun_apply, charFun_apply,
      integral_map (by fun_prop) (by fun_prop),
      integral_map hu.aemeasurable (by fun_prop), integral_map hv.aemeasurable (by fun_prop)]
    simp only [prod_inner_apply, PiLp.inner_apply, Real.inner_apply]
    exact h s t.ofLp.1.ofLp t.ofLp.2
  have hf : Measurable (fun v : EuclideanSpace ℝ ↥s => fun i : ↥s => ⌊v i⌋₊) := by
    exact Measurable.of_eval fun i => ((measurable_pi_apply i).comp
      (MeasurableEquiv.toLp 2 (↥s → ℝ)).symm.measurable).nat_floor
  simpa [Function.comp_def, U, V] using hi.comp hf (Nat.measurable_floor (R := ℝ))

end OracleCount
