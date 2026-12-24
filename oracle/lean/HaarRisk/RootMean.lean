module
public import HaarRisk.OracleMeas
import Mathlib.Tactic

/-! Transfer of mean costs through a square-root comparison. Neither
cost must be bounded away from zero. -/
open MeasureTheory
noncomputable section
@[expose] public section
namespace OracleCount.HaarRisk

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

private theorem root_mean_one {U V E : Ω → ℝ}
    (hu : ∀ ω, 0 ≤ U ω) (hv : ∀ ω, 0 ≤ V ω)
    (hi : Integrable U μ) (hj : Integrable V μ) (he : Integrable E μ)
    (hE : ∀ ω, E ω = (√(U ω)-√(V ω))^2) :
    √(∫ ω, U ω ∂μ) - √(∫ ω, V ω ∂μ) ≤ √(∫ ω, E ω ∂μ) := by
  have hn : 0 ≤ ∫ ω, E ω ∂μ :=
    integral_nonneg fun ω => (sq_nonneg _).trans_eq (hE ω).symm
  refine tree_sqrt_bound (integral_nonneg hu) (integral_nonneg hv) (Real.sqrt_nonneg _)
    fun y z _ _ => ?_
  rw [Real.sq_sqrt hn,← integral_const_mul,← integral_const_mul,← integral_const_mul,
    ← integral_add (hj.const_mul z) (he.const_mul y),← integral_const_mul]
  refine integral_mono (hi.const_mul _) (((hj.const_mul z).add (he.const_mul y)).const_mul _) ?_
  intro ω
  simp only [hE]
  have h (a b : ℝ) : y*z*a^2 ≤ (y+z)*(z*b^2+y*(a-b)^2) := by
    nlinarith only [sq_nonneg (z*b-y*(a-b))]
  simpa only [Real.sq_sqrt (hu ω),Real.sq_sqrt (hv ω)] using h (√(U ω)) (√(V ω))

theorem root_mean {U V : Ω → ℝ} (hU : Measurable U) (_hV : Measurable V)
    (hu : ∀ ω, 0 ≤ U ω) (hv : ∀ ω, 0 ≤ V ω) (hi : Integrable V μ)
    (he : Integrable (fun ω => (√(U ω)-√(V ω))^2) μ) :
    Integrable U μ ∧ |√(∫ ω, U ω ∂μ) - √(∫ ω, V ω ∂μ)| ≤
      √(∫ ω, (√(U ω)-√(V ω))^2 ∂μ) := by
  have hj : Integrable U μ := by
    refine ((hi.add he).const_mul (2:ℝ)).mono' hU.aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    simp only [Real.norm_of_nonneg (hu ω),Pi.add_apply]
    nlinarith [Real.sq_sqrt (hu ω),Real.sq_sqrt (hv ω),sq_nonneg (√(U ω)-2*√(V ω))]
  exact ⟨hj,abs_sub_le_iff.mpr ⟨root_mean_one hu hv hj hi he (fun _ => rfl),
    root_mean_one hv hu hi hj he (fun _ => sub_sq_comm _ _)⟩⟩

theorem oracle_nonneg (D : ℝ → ℝ → Finset ℝ) (f B : ℝ → ℝ) (m : ℝ) :
    0 ≤ oracleValue D f B m := by
  have : Nonempty {T : Tree // T.Valid 0 0 1 ∧ T.Allowed D 0 1} :=
    ⟨⟨.leaf,zero_lt_one,trivial⟩⟩
  exact le_ciInf fun T => objective_nonneg f B m T.property.1

theorem oracle_integrable [IsFiniteMeasure μ] (D : ℝ → ℝ → Finset ℝ) (f : ℝ → ℝ)
    (m : ℝ) {X : ℝ → Ω → ℝ} (hX : ∀ t, Measurable (X t))
    (hi : Integrable (fun ω => (X 1 ω - X 0 ω)^2) μ) :
    Integrable (fun ω => oracleValue D f (fun x => X x ω) m) μ := by
  refine ((integrable_const (m^2 * SharpRisk.bias f 0 1)).add hi).mono'
    (oracle_measurable D f m hX).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
  rw [Real.norm_of_nonneg (oracle_nonneg _ _ _ _)]
  simpa only [objective,Tree.fold,treeCost,sub_zero,div_one,Pi.add_apply] using
    (oracle_le (D := D) f (fun x => X x ω) m (T := .leaf) (η := 0) zero_lt_one trivial)

end OracleCount.HaarRisk
