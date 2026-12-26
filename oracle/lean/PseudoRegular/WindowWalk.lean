module

public import PseudoRegular.WindowCorrection
public import PseudoRegular.WindowCancel
import Mathlib.Tactic

open MeasureTheory Finset
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular
open SharpRisk

private theorem step_ineq (a b : ℝ) {s : ℝ} (hs : 0 < s) :
    (a-b)^4 ≤ (1+1/s)*a^4 + (16*s+3)*b^4 - 4*(a^3*b) := by
  have h1 : 8*a^2*b^2 ≤ 1/s*a^4 + 16*s*b^4 := by
    field_simp
    nlinarith [sq_nonneg (a^2-4*s*b^2)]
  linarith [sq_nonneg (a*b+b^2)]

private theorem walk_step {a b : (ℕ → ℝ) → ℝ} {n C : ℝ} (hn : 0 ≤ n) (hc : 0 ≤ C)
    (hm : Measurable a) (hm' : Measurable b)
    (ha : Integrable (fun g => a g ^ 4) gaussLaw)
    (hb : Integrable (fun g => b g ^ 4) gaussLaw)
    (he : (∫ g, a g ^ 4 ∂gaussLaw) ≤ 100*C*n^2)
    (hf : (∫ g, b g ^ 4 ∂gaussLaw) ≤ C)
    (hz : Integrable (fun g => a g ^ 3 * b g) gaussLaw → (∫ g, a g ^ 3 * b g ∂gaussLaw) = 0) :
    Integrable (fun g => (a g - b g)^4) gaussLaw ∧
      (∫ g, (a g - b g)^4 ∂gaussLaw) ≤ 100*C*(n+1)^2 := by
  have hs : 0 < n+1 := by positivity
  have hi : Integrable (fun g => a g ^ 3 * b g) gaussLaw := by
    refine (ha.add hb).mono' (by fun_prop) (ae_of_all _ fun g => ?_)
    rw [Real.norm_eq_abs, Pi.add_apply, abs_le]
    constructor <;> nlinarith [sq_nonneg (a g^2-a g*b g),sq_nonneg (a g^2+a g*b g),
      sq_nonneg (a g^2-b g^2),sq_nonneg (b g^2)]
  let s := n+1
  have it : Integrable (fun g => (1+1/s)*a g^4 + (16*s+3)*b g^4 - 4*(a g^3*b g))
      gaussLaw := ((ha.const_mul _).add (hb.const_mul _)).sub (hi.const_mul _)
  have hu := fun g => step_ineq (a g) (b g) hs
  have ix : Integrable (fun g => (a g - b g)^4) gaussLaw := by
    refine it.mono' (by fun_prop) (ae_of_all _ fun g => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact hu g
  refine ⟨ix, (integral_mono ix it hu).trans ?_⟩
  rw [integral_sub (show Integrable (fun g => (1+1/s)*a g^4 + (16*s+3)*b g^4) gaussLaw
    from (ha.const_mul _).add (hb.const_mul _)) (hi.const_mul _),
    integral_add (ha.const_mul _) (hb.const_mul _), integral_const_mul, integral_const_mul,
    integral_const_mul,hz hi]
  unfold s
  refine (sub_le_sub (add_le_add (mul_le_mul_of_nonneg_left he (by positivity))
    (mul_le_mul_of_nonneg_left hf (by positivity))) le_rfl).trans ?_
  field_simp
  nlinarith [mul_nonneg hc (sq_nonneg n),mul_nonneg hc hn]

/-- Fourth moment growth for any stretch of centered additive corrections. -/
theorem window_walk {x C : ℝ} (hc : 0 ≤ C)
    (h : ∀ k, Integrable (fun g => (lagForm k (tent x) g)^4) gaussLaw ∧
      (∫ g, (lagForm k (tent x) g)^4 ∂gaussLaw) ≤ C) (i n : ℕ) :
    Integrable (fun g => (windowB x g (i+n) - windowB x g i)^4) gaussLaw ∧
      (∫ g, (windowB x g (i+n) - windowB x g i)^4 ∂gaussLaw) ≤ 100*C*(n:ℝ)^2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hm : Measurable (fun g => windowB x g (i+n) - windowB x g i) := by
      unfold windowB lagForm lagNoise
      fun_prop
    have hm' : Measurable (lagForm (i+n) (tent x)) := by
      unfold lagForm lagNoise
      fun_prop
    have he (g) : windowB x g (i+n.succ) - windowB x g i =
        windowB x g (i+n) - windowB x g i - lagForm (i+n) (tent x) g := by
      rw [Nat.add_succ]
      simp only [windowB, sum_range_succ]
      ring
    simp_rw [he,Nat.cast_succ]
    exact walk_step (Nat.cast_nonneg n) hc hm hm' ih.1 (h _).1 ih.2 (h _).2 (window_cancel x i n)

end OracleCount.PseudoRegular
