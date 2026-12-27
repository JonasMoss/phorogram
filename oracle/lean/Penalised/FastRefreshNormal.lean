module
public import Penalised.FastPressureGrid
import Mathlib.Tactic

/-! Second and fourth moments for the independent normal coordinates of the Gaussian scale experiment. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.RefreshNormal
open Real MeasureTheory Set Filter Topology MarkedBase ProbabilityTheory
open scoped Classical

abbrev normal := gaussianReal 0 1
abbrev joint (ι : Type) [Fintype ι] := Measure.pi fun _ : ι => normal
def unitScore (x : ℝ) := x^2-1

theorem square : (∫ x, x^2 ∂normal) = 1 := by
  have h := variance_eq_integral (μ := normal) (X := id) aemeasurable_id
  simpa [normal] using h.symm

theorem fourth : (∫ x, x^4 ∂normal) = 3 := by
  let f := fun x : ℝ => exp (x^2/2)
  have hf (x : ℝ) : HasDerivAt f (x * f x) x := by
    convert (((hasDerivAt_id' x).pow 2).div_const 2).exp using 1
    simp [f]
    ring
  have d₁ : deriv f = fun x => x * f x := funext fun x => (hf x).deriv
  have d₂ : deriv (fun x => x*f x) = fun x => (1+x^2)*f x := by
    funext x
    refine ((hasDerivAt_id' x).mul (hf x)).deriv.trans ?_
    ring
  have h₂ (x : ℝ) : HasDerivAt (fun y => (1+y^2)*f y) ((3*x+x^3)*f x) x := by
    convert (((hasDerivAt_id' x).pow 2).const_add (1:ℝ)).mul (hf x) using 1
    simp
    ring
  have d₃ : deriv (fun x => (1+x^2)*f x) = fun x => (3*x+x^3)*f x :=
    funext fun x => (h₂ x).deriv
  have e := iteratedDeriv_mgf_zero (X := id) (μ := normal) (by simp [normal]) 4
  have hm : mgf id normal = f := by
    change mgf (fun x : ℝ => x) normal = f
    simpa [normal,f] using (mgf_fun_id_gaussianReal (μ := 0) (v := 1))
  change iteratedDeriv 4 (mgf id normal) 0 = ∫ x, x^4 ∂normal at e
  rw [← e,hm,iteratedDeriv_succ',d₁,iteratedDeriv_succ',d₂,iteratedDeriv_succ',d₃,
    iteratedDeriv_one]
  have h₃ := ((((hasDerivAt_id' (0:ℝ)).const_mul 3).add
    ((hasDerivAt_id' (0:ℝ)).pow 3)).mul (hf 0)).deriv
  convert h₃ using 1
  simp [f]

theorem int_sq : Integrable (fun x : ℝ => x^2) normal :=
  Integrable.of_integral_ne_zero (by rw [square]; norm_num)

theorem int_four : Integrable (fun x : ℝ => x^4) normal :=
  Integrable.of_integral_ne_zero (by rw [fourth]; norm_num)

theorem zero : (∫ x, unitScore x ∂normal) = 0 := by
  simp only [unitScore]
  rw [integral_sub int_sq (integrable_const _),square]
  simp

theorem two : (∫ x, unitScore x ^ 2 ∂normal) = 2 := by
  simp_rw [show ∀ x, unitScore x ^ 2 = x^4 - 2*x^2 + 1 by intro x; unfold unitScore; ring]
  have hs : Integrable (fun x => x^4 - 2*x^2) normal := int_four.sub (int_sq.const_mul 2)
  rw [integral_add hs (integrable_const _),
    integral_sub int_four (int_sq.const_mul 2),integral_const_mul,fourth,square]
  norm_num

variable {ι : Type} [Fintype ι]

def term (i : ι) (z : ι → ℝ) := unitScore (z i)

omit [Fintype ι] in
theorem term_meas (i : ι) : Measurable (term i) := by unfold term unitScore; fun_prop

theorem mean (i : ι) : (∫ z, term i z ∂joint ι) = 0 :=
  (integral_comp_eval (μ := fun _ : ι => normal) (i := i) (f := unitScore)
    (by unfold unitScore; fun_prop)).trans zero

theorem second (i : ι) : (∫ z, term i z ^ 2 ∂joint ι) = 2 :=
  (integral_comp_eval (μ := fun _ : ι => normal) (i := i) (f := fun x => unitScore x ^ 2)
    (by unfold unitScore; fun_prop)).trans two

theorem lp (i : ι) : MemLp (term i) 2 (joint ι) :=
  (memLp_two_iff_integrable_sq (term_meas i).aestronglyMeasurable).mpr
    (Integrable.of_integral_ne_zero (by rw [second]; norm_num))

end OracleCount.Penalised.Extreme.Fast.RefreshNormal
