module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-!
# A smooth bump with integral 0

`bump x = exp (-1/x - 1/(1-x)) (1 - 2x)` on `(0,1)`, and 0 elsewhere. It is smooth, its integral
is 0, and its first two derivatives have finitely many zeros in `(0,1)`.
-/

open Set Filter MeasureTheory
open scoped Topology ContDiff
noncomputable section
@[expose] public section
namespace CantorBins.Bumps

/-- The bump. -/
def bump (x : ℝ) : ℝ := expNegInvGlue x * expNegInvGlue (1 - x) * (1 - 2 * x)

theorem bump_smooth : ContDiff ℝ ∞ bump :=
  ((expNegInvGlue.contDiff).mul (expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id))).mul
    (contDiff_const.sub (contDiff_const.mul contDiff_id))

theorem bump_zero {x : ℝ} (h : x ∉ Ioo (0 : ℝ) 1) : bump x = 0 := by
  rcases le_or_gt x 0 with h1 | h1
  · rw [bump, expNegInvGlue.zero_of_nonpos h1]; simp
  · rw [bump, expNegInvGlue.zero_of_nonpos (sub_nonpos.2 (not_lt.1 fun h2 => h ⟨h1, h2⟩))]; simp

theorem bump_int (a b : ℝ) : IntervalIntegrable bump volume a b :=
  bump_smooth.continuous.intervalIntegrable _ _

/-- The bump is odd about 1/2. -/
theorem bump_integral : ∫ x in (0 : ℝ)..1, bump x = 0 := by
  have h : ∫ x in (0 : ℝ)..1, bump (1 - x) = ∫ x in (0 : ℝ)..1, bump x := by
    rw [intervalIntegral.integral_comp_sub_left]; simp
  have e : (fun x => bump (1 - x)) = fun x => -bump x := by
    funext x; simp only [bump, sub_sub_cancel]; ring
  rw [e, intervalIntegral.integral_neg] at h
  linarith

/-- The integral from the left of the bump to a place outside of it is 0. -/
theorem bump_prim {a x : ℝ} (ha : a ≤ 0) (hx : x ∉ Icc (0 : ℝ) 1) : ∫ t in a..x, bump t = 0 := by
  have zero {a b : ℝ} (h : ∀ t ∈ uIcc a b, t ∉ Ioo (0 : ℝ) 1) : ∫ t in a..b, bump t = 0 := by
    rw [intervalIntegral.integral_congr fun t ht => bump_zero (h t ht)]; simp
  rcases lt_or_ge x 0 with h | h
  · exact zero fun t ht ht' => by
      have := ht.2; rw [max_def] at this; split_ifs at this <;> linarith [ht'.1]
  · have h1 : 1 < x := not_le.1 fun h1 => hx ⟨h, h1⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals (bump_int a 0) (bump_int 0 x),
      ← intervalIntegral.integral_add_adjacent_intervals (bump_int 0 1) (bump_int 1 x),
      bump_integral, zero fun t ht ht' => by rw [uIcc_of_le ha] at ht; exact ht.2.not_gt ht'.1,
      zero fun t ht ht' => by rw [uIcc_of_le h1.le] at ht; exact ht.1.not_gt ht'.2]
    simp

/-! ### Derivatives -/

/-- The exponential factor. -/
def core (x : ℝ) : ℝ := Real.exp (-x⁻¹ - (1 - x)⁻¹)

theorem bump_eq {x : ℝ} (h : x ∈ Ioo (0 : ℝ) 1) : bump x = core x * (1 - 2 * x) := by
  rw [bump, core, expNegInvGlue, expNegInvGlue, ite_eq_right (not_le.2 h.1),
    ite_eq_right (not_le.2 (sub_pos.2 h.2)), ← Real.exp_add, ← sub_eq_add_neg]

theorem core_deriv {x : ℝ} (h : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt core (core x * (1 - 2 * x) / (x * (1 - x)) ^ 2) x := by
  have h0 : x ≠ 0 := h.1.ne'
  have h1 : 1 - x ≠ 0 := (sub_pos.2 h.2).ne'
  have k := ((hasDerivAt_inv h0).fun_neg.fun_sub
    (((hasDerivAt_id x).const_sub 1).fun_inv h1)).exp
  refine (k.congr_deriv ?_ : HasDerivAt core _ x)
  simp only [core, id]
  field_simp
  ring

open Polynomial in
/-- The numerator of the first derivative. -/
def num₁ : ℝ[X] := (1 - 2 * X) ^ 2 - 2 * (X * (1 - X)) ^ 2

open Polynomial in
/-- The numerator of the second derivative. -/
def num₂ : ℝ[X] := (1 - 2 * X) * num₁ + derivative num₁ * (X * (1 - X)) ^ 2 -
  num₁ * derivative ((X * (1 - X)) ^ 2)

theorem first {x : ℝ} (h : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt bump (core x * num₁.eval x / (x * (1 - x)) ^ 2) x := by
  have h0 : x ≠ 0 := h.1.ne'
  have h1 : 1 - x ≠ 0 := (sub_pos.2 h.2).ne'
  have k := (core_deriv h).fun_mul (((hasDerivAt_id x).const_mul 2).const_sub 1)
  refine (HasDerivAt.congr_of_eventuallyEq ?_ (Filter.eventually_of_mem (Ioo_mem_nhds h.1 h.2)
    fun y hy => bump_eq hy))
  refine (k.congr_deriv ?_ : HasDerivAt (fun y => core y * (1 - 2 * y)) _ x)
  simp only [num₁, id, Polynomial.eval_sub, Polynomial.eval_pow,
    Polynomial.eval_mul, Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_ofNat]
  field_simp
  ring

theorem second {x : ℝ} (h : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (deriv bump) (core x * num₂.eval x / (x * (1 - x)) ^ 4) x := by
  have h0 : x ≠ 0 := h.1.ne'
  have h1 : 1 - x ≠ 0 := (sub_pos.2 h.2).ne'
  have kD := (((Polynomial.X * (1 - Polynomial.X)) ^ 2 : Polynomial ℝ)).hasDerivAt x
  have k := ((core_deriv h).fun_mul (num₁.hasDerivAt x)).fun_div kD (by simp [h0, h1])
  refine (k.congr_deriv ?_).congr_of_eventuallyEq (Filter.eventually_of_mem
    (Ioo_mem_nhds h.1 h.2) fun y hy => (first hy).deriv.trans (by simp))
  simp only [num₂, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_pow,
    Polynomial.eval_mul, Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_ofNat]
  field_simp

/-- **Off a finite set the first two derivatives are not 0** inside the bump. -/
theorem bump_bent : ∃ C : Finset ℝ, ∀ x ∈ Ioo (0 : ℝ) 1, x ∉ C →
    deriv bump x ≠ 0 ∧ deriv (deriv bump) x ≠ 0 := by
  classical
  have n1 : num₁ ≠ 0 := fun h => by
    have := congrArg (Polynomial.eval 0) h
    simp [num₁] at this
  have n2 : num₂ ≠ 0 := fun h => by
    have := congrArg (Polynomial.eval 0) h
    simp [num₂, num₁, Polynomial.derivative_pow] at this
  refine ⟨num₁.roots.toFinset ∪ num₂.roots.toFinset, fun x hx hC => ?_⟩
  simp only [Finset.mem_union, Multiset.mem_toFinset, Polynomial.mem_roots n1,
    Polynomial.mem_roots n2, Polynomial.IsRoot, not_or] at hC
  have h0 : x ≠ 0 := hx.1.ne'
  have h1 : 1 - x ≠ 0 := (sub_pos.2 hx.2).ne'
  have h2 : core x ≠ 0 := (Real.exp_pos _).ne'
  rw [(first hx).deriv, (second hx).deriv]
  exact ⟨div_ne_zero (mul_ne_zero h2 hC.1) (by positivity),
    div_ne_zero (mul_ne_zero h2 hC.2) (by positivity)⟩

end CantorBins.Bumps
