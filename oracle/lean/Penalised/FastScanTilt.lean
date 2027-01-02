module
public import Penalised.Bridge
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-! Change of measure at a deterministic endpoint for continuous Wiener paths. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.ScanTilt
open MeasureTheory ProbabilityTheory Real OracleCount.Penalised.Local
open scoped NNReal

private theorem scalar {t : ℝ≥0} (ht : 0 < t) (f : ℝ → ℝ) (hf : Measurable f) :
    (∫ x, exp (x - t/2) * f x ∂gaussianReal 0 t) =
    ∫ x, f (x + t) ∂gaussianReal 0 t := by
  have hm : Measurable (fun x : ℝ => x + t) := by fun_prop
  rw [← integral_map hm.aemeasurable hf.aestronglyMeasurable, gaussianReal_map_add_const,
    zero_add, integral_gaussianReal_eq_integral_smul ht.ne',
    integral_gaussianReal_eq_integral_smul ht.ne']
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  have hp : 0 < (t:ℝ) := ht
  simp only [smul_eq_mul, gaussianPDFReal, sub_zero]
  rw [← mul_assoc, mul_assoc _ (exp _) (exp _), ← exp_add]
  have e : -(x^2)/(2*(t:ℝ)) + (x - t/2) = -((x-t)^2)/(2*(t:ℝ)) := by
    field_simp
    ring
  rw [e]

/-- Tilting by the exponential martingale translates the path by a
unit ramp stopped at t. Both integrals are ordinary real integrals. -/
theorem ramp {t : ℝ} (ht : 0 < t) (f : Path → ℝ) (hf : Measurable f)
    (hl : Integrable (fun W : Path => exp (W t - t/2) * f W) wiener)
    (hr : Integrable (fun W : Path => f (W + probe t)) wiener) :
    (∫ W : Path, exp (W t - t/2) * f W ∂wiener) =
      ∫ W : Path, f (W + probe t) ∂wiener := by
  let r : ℝ≥0 := ⟨t,ht.le⟩
  let X := fun W : Path => W - (W t/t) • probe t
  let Y := fun W : Path => W t
  let J := fun W => (X W, Y W)
  let R := fun z : Path × ℝ => z.1 + (z.2/t) • probe t
  have hx : Measurable X := (show Continuous X by unfold X; fun_prop).measurable
  have hy : Measurable Y := ContinuousMap.measurable_eval _
  have hj : Measurable J := hx.prodMk hy
  have hrm : Measurable R := (show Continuous R by unfold R; fun_prop).measurable
  have hi : IndepFun X Y wiener := by
    have h := (bridge_independent ht).comp measurable_id
      (show Measurable (fun x : ℝ => x*t) by fun_prop)
    simpa only [Function.comp_def, id_eq, div_mul_cancel₀ _ ht.ne'] using h
  have law : wiener.map J = (wiener.map X).prod (gaussianReal 0 r) := by
    rw [hi.map_prod_eq_prod_map_map hx.aemeasurable hy.aemeasurable]
    exact congrArg _ (wiener_brownian.toIsPreBrownianReal.hasLaw_eval r).map_eq
  let L := fun z : Path × ℝ => exp (z.2-t/2) * f (R z)
  let H := fun z : Path × ℝ => f (R (z.1, z.2+t))
  have ml : Measurable L := by unfold L; fun_prop
  have mh : Measurable H := by unfold H; fun_prop
  have el : (fun W : Path => exp (W t - t/2) * f W) = L ∘ J := by
    ext W
    simp [L, J, R, X, Y]
  have eh : (fun W : Path => f (W + probe t)) = H ∘ J := by
    ext W
    simp [H, J, R, X, Y, add_div, div_self ht.ne', add_smul]
    congr 1
    abel
  rw [el, ← integrable_map_measure ml.aestronglyMeasurable hj.aemeasurable, law] at hl
  rw [eh, ← integrable_map_measure mh.aestronglyMeasurable hj.aemeasurable, law] at hr
  rw [el, eh, Function.comp_def, Function.comp_def, ← integral_map hj.aemeasurable ml.aestronglyMeasurable,
    ← integral_map hj.aemeasurable mh.aestronglyMeasurable, law,
    integral_prod _ hl, integral_prod _ hr]
  exact integral_congr_ae (Filter.Eventually.of_forall fun W =>
    scalar (t := r) ht (fun x => f (R (W,x))) (by fun_prop))

end OracleCount.Penalised.Extreme.Fast.ScanTilt
