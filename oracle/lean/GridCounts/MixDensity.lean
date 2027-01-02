module
public import GridCounts.VisitExample
public import GridCounts.LongMean
import Mathlib.Tactic

/-! # A density with both kinds of interval

For oracle/notes/ratio-one-general.md, §§2–3. For δ = 1/2 the derivative
of 2/3 + x² is bounded by 2δ on the left half and at least δ on the
right half. The density is strictly positive throughout [0,1].
-/

open MeasureTheory Set Real
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

def quadraticDensity (x : ℝ) := 2/3 + x^2

theorem quadratic_smooth : ContDiffOn ℝ 1 quadraticDensity (Icc 0 1) := by
  unfold quadraticDensity
  fun_prop

theorem quadratic_positive : ∀ x ∈ Icc (0:ℝ) 1, 0 < quadraticDensity x := by
  intro x _
  unfold quadraticDensity
  positivity

theorem quadratic_dens : Dens quadraticDensity (fun x => 2*x) := by
  refine ⟨by unfold quadraticDensity; fun_prop,fun x => by unfold quadraticDensity; positivity,
    fun a b => Continuous.intervalIntegrable (by fun_prop) _ _,
    fun a b => Continuous.intervalIntegrable (by fun_prop) _ _,?_,?_⟩
  · intro a b
    rw [intervalIntegral.integral_const_mul,integral_id]
    unfold quadraticDensity
    ring
  · have hi : IntervalIntegrable (fun x : ℝ => x^2) volume 0 1 :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    unfold quadraticDensity
    rw [intervalIntegral.integral_add intervalIntegrable_const hi,
      intervalIntegral.integral_const,smul_eq_mul,integral_pow]
    norm_num

instance quadratic_probability : IsProbabilityMeasure (densLaw quadraticDensity) :=
  quadratic_dens.prob

theorem quadratic_deriv (x : ℝ) : deriv quadraticDensity x = 2*x := by
  have h := ((hasDerivAt_id' x).pow 2).const_add ((2:ℝ)/3)
  exact h.deriv.trans (by norm_num)

theorem quadratic_flat : BoundedSlope 0 (1/2) (2*(1/2)) quadraticDensity := by
  refine ⟨by norm_num,by unfold quadraticDensity; fun_prop,by unfold quadraticDensity; fun_prop,?_⟩
  intro x hx
  rw [quadratic_deriv,abs_le]
  constructor <;> linarith [hx.1,hx.2]

theorem quadratic_steep : SteepOn (1/2) 1 (1/2) quadraticDensity := by
  refine ⟨by unfold quadraticDensity; fun_prop,by unfold quadraticDensity; fun_prop,Or.inl ?_⟩
  intro x hx
  rw [quadratic_deriv]
  linarith [hx.1]

end OracleCount.GridCone
