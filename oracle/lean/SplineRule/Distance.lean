import SplineRule.Basic

/-! # How far a polynomial of degree s is from lower degrees

On an interval of length `u` a polynomial of degree at most `s` with derivative `a` of order `s` has squared
distance at least `b_s a² u^(2s+1)` from zero (`poly_far`). Since the derivative of order `s` does not see lower
degrees, this bounds its distance from all polynomials of degree below `s`. The constant
`b_s = (s!)²/((2s)!²(2s+1))`, here `polyConst s`, is the best one: it comes from the Legendre polynomial. It is
1/12 for constants and 1/720 for lines. -/

open MeasureTheory Set Polynomial
open scoped Nat
noncomputable section
namespace SplineRule
variable {s : ℕ} {l r : ℝ}

/-- The constant `b_s`. -/
def polyConst (s : ℕ) : ℝ := (s ! : ℝ) ^ 2 / (((2 * s)! : ℝ) ^ 2 * (2 * s + 1))

theorem polyConst_pos (s : ℕ) : 0 < polyConst s := by unfold polyConst; positivity

theorem polyConst_one : polyConst 1 = 1 / 12 := by norm_num [polyConst, Nat.factorial]

theorem polyConst_two : polyConst 2 = 1 / 720 := by norm_num [polyConst, Nat.factorial]

theorem integral_beta (l r : ℝ) (m k : ℕ) : ∫ x in l..r, (x - l) ^ m * (r - x) ^ k =
    (m ! : ℝ) * k ! / (m + k + 1)! * (r - l) ^ (m + k + 1) := by
  induction k generalizing m with
  | zero =>
    have h1 : ∫ x in l..r, (x - l) ^ m * (r - x) ^ 0 = (r - l) ^ (m + 1) / (m + 1) := by
      simp [intervalIntegral.integral_comp_sub_right (fun x => x ^ m) l, integral_pow]
    rw [h1, add_zero, Nat.factorial_succ]
    have : (m ! : ℝ) ≠ 0 := by positivity
    push_cast; field_simp; simp
  | succ k ih =>
    have hd (x : ℝ) : HasDerivAt (fun x => (x - l) ^ (m + 1) * (r - x) ^ (k + 1))
        ((m + 1) * ((x - l) ^ m * (r - x) ^ (k + 1)) - (k + 1) * ((x - l) ^ (m + 1) * (r - x) ^ k)) x := by
      have h1 := ((hasDerivAt_id' x).sub_const l).pow (m + 1)
      have h2 := ((hasDerivAt_id' x).const_sub r).pow (k + 1)
      convert h1.mul h2 using 1
      simp; ring
    have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := l) (b := r) (fun x _ => hd x)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, ih] at h1
    simp only [sub_self, ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true, zero_pow,
      mul_zero, zero_mul] at h1
    have h2 : (m + 1 + k + 1) = m + (k + 1) + 1 := by ring
    rw [h2, Nat.factorial_succ m] at h1
    rw [Nat.factorial_succ k]
    push_cast at h1 ⊢
    have h3 : (m:ℝ) + 1 ≠ 0 := by positivity
    refine mul_left_cancel₀ h3 ?_
    linear_combination h1

/-- Integrate by parts `k` times. -/
theorem integral_parts (w : ℝ[X]) (k : ℕ) (hl : ∀ i < k, (derivative^[i] w).eval l = 0)
    (hr : ∀ i < k, (derivative^[i] w).eval r = 0) (q : ℝ[X]) :
    ∫ x in l..r, q.eval x * (derivative^[k] w).eval x =
      (-1) ^ k * ∫ x in l..r, (derivative^[k] q).eval x * w.eval x := by
  induction k generalizing q with
  | zero => simp
  | succ k ih =>
    have h1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := l) (b := r)
      (fun x _ => q.hasDerivAt x) (fun x _ => (derivative^[k] w).hasDerivAt x)
      (q.derivative.continuous.intervalIntegrable _ _)
      ((derivative^[k] w).derivative.continuous.intervalIntegrable _ _)
    rw [hl k (Nat.lt_succ_self k), hr k (Nat.lt_succ_self k),
      ih (fun i hi => hl i (hi.trans (Nat.lt_succ_self k))) (fun i hi => hr i (hi.trans (Nat.lt_succ_self k)))]
      at h1
    simp only [Function.iterate_succ_apply']
    rw [h1, ← Function.iterate_succ_apply, ← Function.iterate_succ_apply' derivative, pow_succ]
    ring

/-- The derivative of order `s` of a polynomial of degree at most `s`. -/
theorem top_derivative {q : ℝ[X]} (hq : q.natDegree ≤ s) : derivative^[s] q = C ((s ! : ℝ) * q.coeff s) := by
  have h1 : (derivative^[s] q).natDegree ≤ 0 := by
    have := natDegree_iterate_derivative q s; omega
  rw [eq_C_of_natDegree_le_zero h1, coeff_iterate_derivative]
  simp [Nat.descFactorial_self]

/-- **A polynomial of degree `s` is far from zero.** Here `s! q_s` is its derivative of order `s`. -/
theorem poly_far {q : ℝ[X]} (hq : q.natDegree ≤ s) (hlr : l ≤ r) :
    polyConst s * ((s ! : ℝ) * q.coeff s) ^ 2 * (r - l) ^ (2 * s + 1) ≤ ∫ x in l..r, q.eval x ^ 2 := by
  set a := (s ! : ℝ) * q.coeff s
  set w : ℝ[X] := (X - C l) ^ s * (X - C r) ^ s
  have hw0 (b : ℝ) (hb : (X - C b) ^ s ∣ w) (i : ℕ) (hi : i < s) : (derivative^[i] w).eval b = 0 := by
    have h1 := pow_sub_dvd_iterate_derivative_of_pow_dvd i hb
    exact dvd_iff_isRoot.mp ((dvd_pow_self _ (by omega)).trans h1)
  have hl := hw0 l (dvd_mul_right _ _)
  have hr := hw0 r (dvd_mul_left _ _)
  have hm : w.Monic := ((monic_X_sub_C l).pow s).mul ((monic_X_sub_C r).pow s)
  have hdeg : w.natDegree = 2 * s := by
    rw [((monic_X_sub_C l).pow s).natDegree_mul ((monic_X_sub_C r).pow s), (monic_X_sub_C l).natDegree_pow,
      (monic_X_sub_C r).natDegree_pow, natDegree_X_sub_C, natDegree_X_sub_C]; ring
  set L := derivative^[s] w
  have hL : derivative^[s] L = C ((2 * s)! : ℝ) := by
    rw [← Function.iterate_add_apply, ← two_mul, top_derivative hdeg.le]
    rw [show w.coeff (2 * s) = 1 by rw [← hdeg]; exact hm, mul_one]
  set W := ∫ x in l..r, (x - l) ^ s * (r - x) ^ s with hW
  have hwW : ∫ x in l..r, w.eval x = (-1) ^ s * W := by
    rw [hW, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp only [w, eval_mul, eval_pow, eval_sub, eval_X, eval_C]
    rw [← neg_sub r x, neg_pow]; ring
  have hs1 : ((-1:ℝ) ^ s) * (-1) ^ s = 1 := by rw [← mul_pow]; norm_num
  have h1 : ∫ x in l..r, q.eval x * L.eval x = a * W := by
    rw [integral_parts w s hl hr q, top_derivative hq]
    simp only [eval_C]
    rw [intervalIntegral.integral_const_mul, hwW]
    linear_combination (a * W) * hs1
  have h2 : ∫ x in l..r, L.eval x * L.eval x = (2 * s)! * W := by
    rw [integral_parts w s hl hr L, hL]
    simp only [eval_C]
    rw [intervalIntegral.integral_const_mul, hwW]
    linear_combination (((2 * s)! : ℝ) * W) * hs1
  have hf : (0:ℝ) < (2 * s)! := by positivity
  set t := a / (2 * s)!
  have h3 : 0 ≤ ∫ x in l..r, (q.eval x - t * L.eval x) ^ 2 :=
    intervalIntegral.integral_nonneg hlr fun _ _ => sq_nonneg _
  have h4 : ∫ x in l..r, (q.eval x - t * L.eval x) ^ 2 =
      (∫ x in l..r, q.eval x ^ 2) - 2 * t * (a * W) + t ^ 2 * ((2 * s)! * W) := by
    rw [← h1, ← h2, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub, ← intervalIntegral.integral_add]
    · exact intervalIntegral.integral_congr fun x _ => by ring
    all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _
  have h5 : 2 * t * (a * W) - t ^ 2 * ((2 * s)! * W) = a ^ 2 * W / (2 * s)! := by
    simp only [t]; field_simp; ring
  have h6 : polyConst s * a ^ 2 * (r - l) ^ (2 * s + 1) = a ^ 2 * W / (2 * s)! := by
    rw [hW, integral_beta, ← two_mul, polyConst, Nat.factorial_succ]
    push_cast; field_simp
  linarith

end SplineRule
