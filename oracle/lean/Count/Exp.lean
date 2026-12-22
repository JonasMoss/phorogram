module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! # A one-sided exponential bound for Bernstein's inequality -/

@[expose] public section
namespace OracleCount
open Real

/-- The denominator-free bound also covers arbitrarily large negative jumps.
Multiplying the slack by 6 exp(-x) gives a convex function tangent to zero
at the origin. -/
theorem exp_bernstein (x : ℝ) :
    (1 - x / 3) * (exp x - 1 - x) ≤ x ^ 2 / 2 := by
  let g := fun t : ℝ => (t ^ 2 + t * 4 + 6) * exp (-t) + t * 2 - 6
  let dg := fun t : ℝ => 2 - (t ^ 2 + t * 2 + 2) * exp (-t)
  have hg (t : ℝ) : HasDerivAt g (dg t) t := by
    have ht := hasDerivAt_id' t
    convert (((((ht.pow 2).add (ht.mul_const 4)).add_const 6).mul
      ht.neg.exp).add (ht.mul_const 2)).sub_const 6 using 1
    unfold dg
    simp
    ring
  have hdg (t : ℝ) : HasDerivAt dg (t ^ 2 * exp (-t)) t := by
    have ht := hasDerivAt_id' t
    convert ((((ht.pow 2).add (ht.mul_const 2)).add_const 2).mul
      ht.neg.exp).const_sub 2 using 1
    simp
    ring
  have hm : Monotone dg := monotone_of_hasDerivAt_nonneg hdg
    (fun t => mul_nonneg (sq_nonneg _) (exp_pos _).le)
  have h₀ : dg 0 = 0 := by simp [dg]
  have hc : Continuous g := continuous_iff_continuousAt.mpr fun t => (hg t).continuousAt
  have hmin : g 0 ≤ g x := by
    rcases le_total 0 x with hx | hx
    · have h := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici (0 : ℝ))
        hc.continuousOn (f' := dg) (fun t _ => (hg t).hasDerivWithinAt)
        (fun t ht => h₀.ge.trans (hm (interior_subset ht : 0 ≤ t)))
      exact h (Set.mem_Ici.mpr le_rfl) hx hx
    · have h := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Iic (0 : ℝ))
        hc.continuousOn (f' := dg) (fun t _ => (hg t).hasDerivWithinAt)
        (fun t ht => (hm (interior_subset ht : t ≤ 0)).trans h₀.le)
      exact h hx (Set.mem_Iic.mpr le_rfl) hx
  have h := mul_le_mul_of_nonneg_right hmin (exp_pos x).le
  rw [show g 0 = 0 by simp [g], zero_mul] at h
  unfold g at h
  rw [sub_mul, add_mul, mul_assoc, ← exp_add, neg_add_cancel, exp_zero] at h
  linarith

/-- A single upper bound b on the jumps suffices for the linear term. -/
theorem exp_bernstein_of_le {x b : ℝ} (h : x ≤ b) :
    (1 - b / 3) * (exp x - 1 - x) ≤ x ^ 2 / 2 := by
  refine le_trans ?_ (exp_bernstein x)
  exact mul_le_mul_of_nonneg_right (by linarith) (by linarith [add_one_le_exp x])

end OracleCount
