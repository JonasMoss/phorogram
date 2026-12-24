module

public import GeneralPilot.Series
public import Mathlib.RingTheory.Polynomial.ShiftedLegendre
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Tactic

/-! # The Legendre polynomials on [0,1]

mathlib defines the shifted Legendre polynomials. Their differential equation gives orthogonality
(`leg_orth`) and the bound |P| ≤ 1 (`leg_sq_le`), and the recursion in the degree gives the norms
(`leg_norm`). `legendre k` is √(2k+1) times the polynomial of degree k. -/

open MeasureTheory Set Polynomial
noncomputable section
@[expose] public section
namespace OracleCount.GeneralPilot

/-- The shifted Legendre polynomial with real coefficients. -/
def legP (n : ℕ) : ℝ[X] := (shiftedLegendre n).map (Int.castRingHom ℝ)

namespace Legendre

def a (n k : ℕ) : ℝ := (-1)^k * n.choose k * (n+k).choose n

theorem coeff_legP (n k : ℕ) : (legP n).coeff k = a n k := by
  simp [legP, coeff_map, coeff_shiftedLegendre, a]

theorem a_zero (n : ℕ) : a n 0 = 1 := by simp [a]

theorem a_big {n k : ℕ} (h : n < k) : a n k = 0 := by simp [a, Nat.choose_eq_zero_of_lt h]

/-- The next coefficient. -/
theorem a_succ (n k : ℕ) : ((k:ℝ)+1)^2 * a n (k+1) = -((n:ℝ)-k) * (n+k+1) * a n k := by
  rcases lt_or_ge n k with h | h
  · rw [a_big h, a_big (h.trans k.lt_succ_self)]; ring
  have h1 : (n.choose (k+1) : ℝ) * (k+1) = n.choose k * (n-k) := by
    rw [← Nat.cast_sub h]; exact_mod_cast Nat.choose_succ_right_eq n k
  have h2 : ((n+(k+1)).choose n : ℝ) * (k+1) = (n+k).choose n * (n+k+1) := by
    have e1 : (n+(k+1)).choose n = (n+k+1).choose (k+1) := 
      Nat.choose_symm_of_eq_add (by omega)
    have e2 : (n+k).choose n = (n+k).choose k := Nat.choose_symm_of_eq_add (by omega)
    have h3 := Nat.add_one_mul_choose_eq (n+k) k
    rw [e1, e2]
    have h4 : (((n+k+1 : ℕ):ℝ)) * (n+k).choose k = (n+k+1).choose (k+1) * ((k+1 : ℕ):ℝ) := by
      exact_mod_cast h3
    push_cast at h4
    linarith
  unfold a
  calc _ = -(-1)^k * ((n.choose (k+1) : ℝ) * (k+1)) * (((n+(k+1)).choose n : ℝ) * (k+1)) := by ring
    _ = _ := by rw [h1, h2]; ring

/-- The same coefficient one degree up. -/
theorem a_deg (n k : ℕ) : ((n:ℝ)+1-k) * a (n+1) k = (n+1+k) * a n k := by
  rcases lt_or_ge (n+1) k with h | h
  · rw [a_big h, a_big (n.lt_succ_self.trans h)]; ring
  have h1 : ((n+1).choose k : ℝ) * (n+1-k) = n.choose k * (n+1) := by
    have h3 := Nat.choose_mul_succ_eq n k
    have h4 : (n.choose k : ℝ) * ((n+1 : ℕ):ℝ) = (n+1).choose k * ((n+1-k : ℕ):ℝ) := by
      exact_mod_cast h3
    rw [Nat.cast_sub h] at h4
    push_cast at h4
    linarith
  have h2 : ((n+1+k).choose (n+1) : ℝ) * (n+1) = (n+k).choose n * (n+1+k) := by
    have h3 := Nat.add_one_mul_choose_eq (n+k) n
    have h4 : (((n+k+1 : ℕ):ℝ)) * (n+k).choose n = (n+k+1).choose (n+1) * ((n+1 : ℕ):ℝ) := by
      exact_mod_cast h3
    rw [show n+1+k = n+k+1 by omega]
    push_cast at h4
    linarith
  have hn : (n:ℝ)+1 ≠ 0 := by positivity
  apply mul_right_cancel₀ hn
  unfold a
  calc _ = (-1)^k * (((n+1).choose k : ℝ) * (n+1-k)) * (((n+1+k).choose (n+1) : ℝ) * (n+1)) := by ring
    _ = _ := by rw [h1, h2]; ring

/-- The recursion for the coefficients. -/
theorem a_rec (n k : ℕ) : ((n:ℝ)+2) * a (n+2) (k+1) =
    (2*n+3) * (a (n+1) (k+1) - 2 * a (n+1) k) - (n+1) * a n (k+1) := by
  have s0 := a_succ n k
  have s1 := a_succ (n+1) k
  have s2 := a_succ (n+2) k
  have d0 := a_deg n k
  have d1 := a_deg (n+1) k
  have hk : ((k:ℝ)+1)^2 ≠ 0 := by positivity
  push_cast at s1 s2 d1
  apply mul_left_cancel₀ hk
  have e : ((k:ℝ)+1)^2 * (((n:ℝ)+2) * a (n+2) (k+1)) - ((k:ℝ)+1)^2 *
      ((2*n+3) * (a (n+1) (k+1) - 2 * a (n+1) k) - (n+1) * a n (k+1)) =
      -(n+2) * (n+2-k) * (n+2+k+1) * a (n+2) k + (2*n+3) * ((n+1-k) * (n+1+k+1)) * a (n+1) k
        + 2 * (2*n+3) * (k+1)^2 * a (n+1) k - (n+1) * (n-k) * (n+k+1) * a n k := by
    linear_combination (n+2) * s2 - (2*n+3) * s1 + (n+1) * s0
  have d1' : ((n:ℝ)+2-k) * a (n+2) k = (n+2+k) * a (n+1) k := by linear_combination d1
  refine sub_eq_zero.mp (e.trans ?_)
  linear_combination (-(n+2) * (n+2+k+1)) * d1' + ((n+1) * (n-k)) * d0

/-- The recursion in the degree. -/
theorem legP_rec (n : ℕ) : C ((n:ℝ)+2) * legP (n+2) =
    C (2*(n:ℝ)+3) * (legP (n+1) - C 2 * (X * legP (n+1))) - C ((n:ℝ)+1) * legP n := by
  ext k
  simp only [coeff_sub, coeff_C_mul, coeff_legP]
  cases k with
  | zero => simp only [coeff_X_mul_zero, a_zero]; ring
  | succ k => rw [coeff_X_mul, coeff_legP]; exact a_rec n k

/-- The differential equation, with X(1-X)P' as one term. -/
theorem legP_ode (n : ℕ) : derivative (X * (1 - X) * derivative (legP n)) =
    -(C ((n:ℝ)*(n+1)) * legP n) := by
  have e : X * (1 - X) * derivative (legP n) =
      X * derivative (legP n) - X * (X * derivative (legP n)) := by ring
  ext k
  rw [e, coeff_derivative, coeff_sub, coeff_X_mul, coeff_X_mul, coeff_derivative, coeff_neg,
    coeff_C_mul, coeff_legP, coeff_legP]
  have h := a_succ n k
  cases k with
  | zero => rw [coeff_X_mul_zero]; push_cast at h ⊢; linear_combination h
  | succ k => rw [coeff_X_mul, coeff_derivative, coeff_legP]; push_cast at h ⊢; linear_combination h

theorem eval_zero (n : ℕ) : (legP n).eval 0 = 1 := by
  rw [← coeff_zero_eq_eval_zero, coeff_legP, a_zero]

theorem eval_one_sq (n : ℕ) : (legP n).eval 1 ^ 2 = 1 := by
  have h := shiftedLegendre_eval_symm n (1:ℝ)
  have e (x : ℝ) : aeval x (shiftedLegendre n) = (legP n).eval x := by
    rw [legP, eval_map, aeval_def]; rfl
  rw [e, e, sub_self, eval_zero, mul_one] at h
  rw [h, ← pow_mul, mul_comm, pow_mul]; norm_num

theorem poly_int (p : ℝ[X]) : ∫ x in (0:ℝ)..1, (derivative p).eval x = p.eval 1 - p.eval 0 :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => p.hasDerivAt x)
    ((derivative p).continuous.intervalIntegrable _ _)

theorem leg_orth {m n : ℕ} (h : m ≠ n) : ∫ x in (0:ℝ)..1, (legP m).eval x * (legP n).eval x = 0 := by
  let F := X * (1-X) * derivative (legP m) * legP n - X * (1-X) * derivative (legP n) * legP m
  have hF : derivative F = C ((n:ℝ)*(n+1) - m*(m+1)) * (legP m * legP n) := by
    unfold F
    rw [derivative_sub, derivative_mul, derivative_mul (g := legP m), legP_ode, legP_ode, C_sub]
    ring
  have h1 := poly_int F
  rw [hF] at h1
  simp only [eval_mul, eval_C, F, eval_sub, eval_X, eval_one] at h1
  rw [intervalIntegral.integral_const_mul] at h1
  have h2 : ((n:ℝ)*(n+1) - m*(m+1)) ≠ 0 := by
    have : ((n:ℝ)*(n+1) - m*(m+1)) = (n-m)*(n+m+1) := by ring
    rw [this]
    exact mul_ne_zero (sub_ne_zero.mpr (by exact_mod_cast h.symm)) (by positivity)
  refine (mul_eq_zero.mp (h1.trans ?_)).resolve_left h2
  ring

/-- The square integral of a product with the recursion. -/
theorem rec_int (n k : ℕ) : ((n:ℝ)+2) * ∫ x in (0:ℝ)..1, (legP (n+2)).eval x * (legP k).eval x =
    (2*n+3) * ((∫ x in (0:ℝ)..1, (legP (n+1)).eval x * (legP k).eval x) -
      2 * ∫ x in (0:ℝ)..1, x * ((legP (n+1)).eval x * (legP k).eval x)) -
    (n+1) * ∫ x in (0:ℝ)..1, (legP n).eval x * (legP k).eval x := by
  have ii {u : ℝ → ℝ} (hu : Continuous u) : IntervalIntegrable u volume 0 1 := hu.intervalIntegrable _ _
  simp only [← intervalIntegral.integral_const_mul]
  rw [← intervalIntegral.integral_sub (ii (by fun_prop)) (ii (by fun_prop)),
    ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub (ii (by fun_prop)) (ii (by fun_prop))]
  refine intervalIntegral.integral_congr fun x _ => ?_
  have h := congrArg (fun p => p.eval x * (legP k).eval x) (legP_rec n)
  simp only [eval_sub, eval_mul, eval_C, eval_X] at h
  linear_combination h

theorem legP_zero : legP 0 = 1 := by
  ext k; rw [coeff_legP]
  cases k with
  | zero => simp [a_zero]
  | succ k => rw [a_big k.succ_pos, coeff_one, ite_eq_right k.succ_ne_zero]

theorem legP_one : legP 1 = 1 - C 2 * X := by
  ext k; rw [coeff_legP]
  match k with
  | 0 => simp [a_zero]
  | 1 => norm_num [a, coeff_one]
  | k+2 => rw [a_big (by omega)]; simp [coeff_one]

theorem leg_norm : ∀ n : ℕ, (2*(n:ℝ)+1) * ∫ x in (0:ℝ)..1, (legP n).eval x * (legP n).eval x = 1
  | 0 => by simp [legP_zero]
  | 1 => by
    simp only [legP_one, eval_sub, eval_one, eval_mul, eval_C, eval_X]
    have e (x : ℝ) : (1 - 2*x) * (1 - 2*x) = 1 - 4*x + 4*x^2 := by ring
    have ii {u : ℝ → ℝ} (hu : Continuous u) : IntervalIntegrable u volume 0 1 :=
      hu.intervalIntegrable _ _
    simp only [e]
    rw [intervalIntegral.integral_add (ii (by fun_prop)) (ii (by fun_prop)),
      intervalIntegral.integral_sub (ii (by fun_prop)) (ii (by fun_prop)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_id,
      integral_pow]
    norm_num
  | n+2 => by
    have ih := leg_norm (n+1)
    have h1 := rec_int n (n+2)
    have h2 := rec_int (n+1) (n+1)
    rw [leg_orth (by omega : n+1 ≠ n+2), leg_orth (by omega : n ≠ n+2)] at h1
    rw [leg_orth (by omega : n+1+2 ≠ n+1), leg_orth (by omega : n+1+1 ≠ n+1)] at h2
    have e : (∫ x in (0:ℝ)..1, x * ((legP (n+1)).eval x * (legP (n+2)).eval x)) =
        ∫ x in (0:ℝ)..1, x * ((legP (n+1+1)).eval x * (legP (n+1)).eval x) :=
      intervalIntegral.integral_congr fun x _ => by ring
    rw [e] at h1
    push_cast at ih h2 ⊢
    have hn : (n:ℝ)+2 ≠ 0 := by positivity
    have hm : 2*(n:ℝ)+3 ≠ 0 := by positivity
    apply mul_left_cancel₀ hn
    linear_combination (2*(n:ℝ)+5) * h1 - (2*n+3) * h2 + (n+2) * ih

/-- **The polynomials are at most one.** The function P² + x(1-x)P'²/(n(n+1)) falls on [0,1/2] and
rises on [1/2,1], and it is one at both ends. -/
theorem leg_sq_le (n : ℕ) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : (legP n).eval x ^ 2 ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [legP_zero]
  let l : ℝ := n*(n+1)
  have hl : 0 < l := by unfold l; positivity
  let p := legP n
  let q := derivative p
  let F : ℝ[X] := C l * p^2 + X * (1-X) * q^2
  have hode : (1 - 2*X) * q + X * (1-X) * derivative q = -(C l * p) := by
    have h := legP_ode n
    rw [derivative_mul, derivative_mul, derivative_X, derivative_sub, derivative_one,
      derivative_X] at h
    unfold q p
    linear_combination h
  have hF : derivative F = -((1 - 2*X) * q^2) := by
    have e : derivative F = C l * (2 * p * q) + ((1 - 2*X) * q^2 + X * (1-X) * (2 * q * derivative q)) := by
      unfold F
      rw [sq, sq, derivative_add, derivative_mul, derivative_C, derivative_mul, derivative_mul,
        derivative_mul, derivative_mul, derivative_X, derivative_sub, derivative_one, derivative_X]
      change _ + C l * (q * p + p * q) + _ = _
      ring
    rw [e]
    linear_combination 2 * q * hode
  have hd (y : ℝ) : HasDerivAt (fun y => F.eval y) (-((1 - 2*y) * q.eval y ^ 2)) y := by
    have h := F.hasDerivAt y
    rw [hF] at h
    simpa using h
  have ends : F.eval 0 = l ∧ F.eval 1 = l := by
    constructor
    · simp [F, p, eval_zero]
    · simp only [F, eval_add, eval_mul, eval_C, eval_pow, eval_X, eval_sub, eval_one]
      rw [show p.eval 1 ^ 2 = 1 from eval_one_sq n]; ring
  have hle : F.eval x ≤ l := by
    rcases le_total x (1/2) with h | h
    · have ha : AntitoneOn (fun y => F.eval y) (Icc 0 (1/2)) :=
        antitoneOn_of_deriv_nonpos (convex_Icc _ _) F.continuous.continuousOn
          F.differentiable.differentiableOn fun y hy => by
            rw [interior_Icc] at hy
            rw [(hd y).deriv, neg_nonpos]
            exact mul_nonneg (by linarith [hy.2]) (sq_nonneg _)
      exact (ha ⟨le_rfl, by norm_num⟩ ⟨hx.1, h⟩ hx.1).trans_eq ends.1
    · have hm : MonotoneOn (fun y => F.eval y) (Icc (1/2) 1) :=
        monotoneOn_of_deriv_nonneg (convex_Icc _ _) F.continuous.continuousOn
          F.differentiable.differentiableOn fun y hy => by
            rw [interior_Icc] at hy
            rw [(hd y).deriv]
            nlinarith [hy.1, sq_nonneg (q.eval y), mul_nonneg (by linarith [hy.1] : 0 ≤ 2*y-1)
              (sq_nonneg (q.eval y))]
      exact (hm ⟨h, hx.2⟩ ⟨by norm_num, le_rfl⟩ hx.2).trans_eq ends.2
  have h0 : 0 ≤ x * (1-x) * q.eval x ^ 2 :=
    mul_nonneg (mul_nonneg hx.1 (by linarith [hx.2])) (sq_nonneg _)
  have h1 : F.eval x = l * p.eval x ^ 2 + x * (1-x) * q.eval x ^ 2 := by simp [F]
  have h2 : l * p.eval x ^ 2 ≤ l * 1 := by linarith
  exact le_of_mul_le_mul_left h2 hl

end Legendre

/-- The Legendre polynomials on [0,1], normalized in L². -/
def legendre (k : ℕ) (x : ℝ) : ℝ := √(2*k+1) * (legP k).eval x

theorem legendre_cont (k : ℕ) : Continuous (legendre k) := by unfold legendre; fun_prop

theorem legendre_ortho : Series.Ortho legendre := by
  intro j k
  have e : (fun x => legendre k x * legendre j x) =
      fun x => √(2*k+1) * √(2*j+1) * ((legP k).eval x * (legP j).eval x) := by
    funext x; unfold legendre; ring
  unfold Series.coef
  rw [e, intervalIntegral.integral_const_mul]
  split
  · next h =>
    subst h
    rw [Real.mul_self_sqrt (by positivity)]
    exact Legendre.leg_norm j
  · next h => rw [Legendre.leg_orth (Ne.symm h), mul_zero]

theorem legendre_sum (J : ℕ) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    ∑ k ∈ Finset.range (J+1), legendre k t ^ 2 ≤ ((J:ℝ)+1)^2 := by
  have h (k : ℕ) : legendre k t ^ 2 ≤ 2*k+1 := by
    rw [legendre, mul_pow, Real.sq_sqrt (by positivity)]
    exact mul_le_of_le_one_right (by positivity) (Legendre.leg_sq_le k ht)
  refine (Finset.sum_le_sum fun k _ => h k).trans_eq ?_
  induction J with
  | zero => simp
  | succ J ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

end OracleCount.GeneralPilot
