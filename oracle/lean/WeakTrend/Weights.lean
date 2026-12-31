module

public import WeakTrend.Hits
public import Mathlib.Analysis.SpecialFunctions.Stirling
public import Mathlib.Data.Nat.Choose.Central
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

/-! # The size of the weights

u(k) = W(k)/e^k is the probability of k events for a Poisson variable with mean k. It is compared
with a(k) = C(2k,k)/4^k. The convolution of a with itself is constant (`cen_conv`), and
∑ L² a(L) has a closed form (`cen_sum`). -/

open Finset Filter Real
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.WeakTrend

/-- W(k) without its exponential growth. -/
def u (k : ℕ) : ℝ := W k * exp (-k)

/-- C(2k,k)/4^k. -/
def cen (k : ℕ) : ℝ := (Nat.centralBinom k : ℝ) / 4^k

variable {k m M : ℕ}

theorem u_pos (k : ℕ) : 0 < u k := mul_pos (W_pos k) (exp_pos _)

theorem W_u (k : ℕ) : W k = u k * exp k := by
  rw [u, mul_assoc, ← exp_add]; simp

theorem u_zero : u 0 = 1 := by simp [u, W]

theorem cen_pos (k : ℕ) : 0 < cen k :=
  div_pos (by exact_mod_cast Nat.centralBinom_pos k) (by positivity)

theorem cen_le (k : ℕ) : cen k ≤ 1 := by
  rw [cen, div_le_one (by positivity)]; exact_mod_cast Nat.centralBinom_le_four_pow k

theorem cen_zero : cen 0 = 1 := by simp [cen]

theorem cen_succ (k : ℕ) : (k+1 : ℝ) * cen (k+1) = (k + 1/2) * cen k := by
  have h : ((k:ℝ)+1) * Nat.centralBinom (k+1) = 2 * (2*k+1) * Nat.centralBinom k := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ k
  unfold cen
  rw [pow_succ]
  field_simp
  linear_combination 2 * h

/-- The convolution of `cen` with itself is 1. -/
theorem cen_conv (r : ℕ) : ∑ i ∈ range (r+1), cen i * cen (r-i) = 1 := by
  have half (r : ℕ) : ∑ i ∈ range (r+1), (i:ℝ) * (cen i * cen (r-i)) =
      r/2 * ∑ i ∈ range (r+1), cen i * cen (r-i) := by
    have h1 := sum_range_reflect (fun i => (i:ℝ) * (cen i * cen (r-i))) (r+1)
    have h2 : ∑ i ∈ range (r+1), ((r+1-1-i : ℕ):ℝ) * (cen (r+1-1-i) * cen (r-(r+1-1-i))) =
        ∑ i ∈ range (r+1), ((r:ℝ) - i) * (cen i * cen (r-i)) := by
      refine sum_congr rfl fun i hi => ?_
      have := mem_range.mp hi
      rw [show r+1-1-i = r-i by omega, show r-(r-i) = i by omega, Nat.cast_sub (by omega)]; ring
    rw [h2] at h1
    simp only [sub_mul, sum_sub_distrib, ← mul_sum] at h1
    linarith
  induction r with
  | zero => simp [cen_zero]
  | succ r ih =>
    have h1 := half (r+1)
    rw [sum_range_succ'] at h1
    simp only [Nat.cast_zero, zero_mul, add_zero, Nat.succ_sub_succ_eq_sub] at h1
    have h2 : ∑ i ∈ range (r+1), ((i+1:ℕ):ℝ) * (cen (i+1) * cen (r-i)) = (r+1)/2 := by
      have h3 := half r
      rw [ih] at h3
      have h4 : ∑ i ∈ range (r+1), ((i+1:ℕ):ℝ) * (cen (i+1) * cen (r-i)) =
          ∑ i ∈ range (r+1), ((i:ℝ) * (cen i * cen (r-i)) + 1/2 * (cen i * cen (r-i))) :=
        sum_congr rfl fun i _ => by
          have := cen_succ i
          push_cast
          linear_combination cen (r-i) * this
      rw [h4, sum_add_distrib, h3, ← mul_sum, ih]; ring
    rw [h2] at h1
    have h5 : (0:ℝ) < r + 1 := by positivity
    push_cast at h1
    have h6 : (r+1:ℝ)/2 * (∑ i ∈ range (r+1+1), cen i * cen (r+1-i) - 1) = 0 := by linarith
    rcases mul_eq_zero.mp h6 with h | h <;> linarith

theorem cen_sum (n : ℕ) : ∑ L ∈ range (n+1), (L:ℝ)^2 * cen L =
    (2/5*(n+1)^2 - 8/15*(n+1) + 2/15) * (n + 1/2) * cen n := by
  induction n with
  | zero => simp [cen_zero]; norm_num
  | succ n ih =>
    rw [sum_range_succ, ih]
    have := cen_succ n
    push_cast
    linear_combination (-(2/5*(n+1:ℝ)^2 - 8/15*(n+1) + 2/15)) * this

/-! ### Stirling -/

theorem u_stirling (hk : 0 < k) : u k = 1/(√(2*k) * Stirling.stirlingSeq k) := by
  have h : (0:ℝ) < k := by exact_mod_cast hk
  have h1 : 0 < √(2*k:ℝ) := by positivity
  have h2 : exp (-(k:ℝ)) = 1/(exp 1)^k := by
    rw [← exp_natCast_mul, mul_one, exp_neg, one_div]
  rw [u, W, Stirling.stirlingSeq, h2, div_pow]
  have := k.factorial_pos
  field_simp

theorem stir_pos (hk : 0 < k) : 0 < Stirling.stirlingSeq k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'; exact Stirling.stirlingSeq'_pos m

theorem stir_anti (hk : 0 < k) (hm : k ≤ m) : Stirling.stirlingSeq m ≤ Stirling.stirlingSeq k := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
  exact Stirling.stirlingSeq'_antitone (by simpa using hm)

theorem u_upper (hk : 0 < k) : u k ≤ 1/√k := by
  have h : (0:ℝ) < k := by exact_mod_cast hk
  have h1 := Stirling.sqrt_pi_le_stirlingSeq hk.ne'
  have h2 : 1 ≤ √π := Real.one_le_sqrt.mpr (by linarith [pi_gt_three])
  rw [u_stirling hk]
  refine one_div_le_one_div_of_le (by positivity) ?_
  have h3 : √(k:ℝ) ≤ √(2*k) := Real.sqrt_le_sqrt (by linarith)
  nlinarith [Real.sqrt_nonneg (k:ℝ)]

theorem u_lower (hk : 0 < k) : 1/(3*√k) ≤ u k := by
  have h : (0:ℝ) < k := by exact_mod_cast hk
  have h1 := stir_anti one_pos (show 1 ≤ k from hk)
  rw [Stirling.stirlingSeq_one] at h1
  have h0 := stir_pos hk
  rw [u_stirling hk]
  refine one_div_le_one_div_of_le (by positivity) ?_
  rw [Real.sqrt_mul (by norm_num)]
  calc √2*√k*Stirling.stirlingSeq k ≤ √2*√k*(exp 1/√2) := by gcongr
    _ = exp 1 * √k := by field_simp
    _ ≤ 3*√k := by gcongr; linarith [exp_one_lt_d9]

/-- u changes slowly. -/
theorem u_ratio (hm : m < M) : u (M-m) ≤ √(M/(M-m)) * u M := by
  have h0 : 0 < M-m := by omega
  have h1 : (0:ℝ) < M - m := by rw [sub_pos]; exact_mod_cast hm
  have hM : (0:ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  rw [u_stirling h0, u_stirling (by omega : 0 < M), Nat.cast_sub hm.le]
  have h2 := stir_anti h0 (Nat.sub_le M m)
  have h3 := stir_pos (show 0 < M by omega)
  have e : √(M/(M-m):ℝ) * (1/(√(2*M) * Stirling.stirlingSeq M)) =
      1/(√(2*(M-m)) * Stirling.stirlingSeq M) := by
    rw [Real.sqrt_div hM.le, Real.sqrt_mul (by norm_num), Real.sqrt_mul (by norm_num)]
    have := Real.sqrt_pos.mpr h1
    have := Real.sqrt_pos.mpr hM
    field_simp
  rw [e]
  refine one_div_le_one_div_of_le (by positivity) ?_
  gcongr

theorem u_anti (h : k ≤ m) : u m ≤ u k := by
  refine antitone_nat_of_succ_le (fun k => ?_) h
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [u_zero]; refine (u_upper one_pos).trans (by simp)
  have h : (0:ℝ) < k := by exact_mod_cast hk
  have h1 : (1 + 1/(k:ℝ))^k ≤ exp 1 := by
    calc _ ≤ (exp (1/k))^k := by gcongr; linarith [add_one_le_exp (1/(k:ℝ))]
      _ = exp 1 := by rw [← exp_natCast_mul]; congr 1; field_simp
  have h2 : (0:ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
  have e1 : u (k+1) = (k+1:ℝ)^k/k.factorial * (exp (-k) * exp (-1)) := by
    rw [u, W, Nat.factorial_succ, ← exp_add]
    push_cast
    rw [show -((k:ℝ)+1) = -k + -1 by ring]
    have : (0:ℝ) < k+1 := by positivity
    rw [pow_succ]; field_simp
  have e2 : (k+1:ℝ)^k = (k:ℝ)^k * (1 + 1/(k:ℝ))^k := by rw [← mul_pow]; congr 1; field_simp
  rw [e1, e2, u, W]
  have h3 : (1 + 1/(k:ℝ))^k * exp (-1) ≤ 1 := by
    rw [exp_neg, ← div_eq_mul_inv, div_le_one (exp_pos _)]; exact h1
  calc _ = (k:ℝ)^k/k.factorial * exp (-k) * ((1 + 1/(k:ℝ))^k * exp (-1)) := by ring
    _ ≤ (k:ℝ)^k/k.factorial * exp (-k) * 1 := by gcongr
    _ = _ := mul_one _

/-- The ratio of the two weights. -/
def rat (k : ℕ) : ℝ := u k / cen k

theorem rat_pos (k : ℕ) : 0 < rat k := div_pos (u_pos k) (cen_pos k)

theorem u_rat (k : ℕ) : u k = cen k * rat k := by rw [rat]; field_simp [(cen_pos k).ne']

theorem rat_stirling (hk : 0 < k) :
    rat k = Stirling.stirlingSeq k / (√2 * Stirling.stirlingSeq (2*k)) := by
  have h : (0:ℝ) < k := by exact_mod_cast hk
  have h1 : (Nat.centralBinom k : ℝ) = (2*k).factorial/(k.factorial * k.factorial) := by
    rw [Nat.centralBinom_eq_two_mul_choose, Nat.choose_eq_factorial_div_factorial (by omega),
      show 2*k-k = k by omega, Nat.cast_div (by
        have := Nat.factorial_mul_factorial_dvd_factorial (show k ≤ 2*k by omega)
        rwa [show 2*k-k = k by omega] at this) (by positivity)]
    push_cast; rfl
  have h2 : exp (-(k:ℝ)) = 1/(exp 1)^k := by
    rw [← exp_natCast_mul, mul_one, exp_neg, one_div]
  have h3 := (2*k).factorial_pos
  have h4 := k.factorial_pos
  have h5 : √(2*(2*k:ℝ)) = √2 * √(2*k) := Real.sqrt_mul (by norm_num) _
  have h6 : (2*(k:ℝ)/exp 1)^(2*k) = 4^k * (k:ℝ)^k * (k:ℝ)^k / (exp 1^k * exp 1^k) := by
    rw [div_pow, mul_pow, pow_mul, pow_mul, pow_mul, show (2:ℝ)^2 = 4 by norm_num, sq, sq, mul_pow,
      mul_pow]; ring
  have h7 : √(2:ℝ) * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  rw [rat, u, W, cen, h1, h2, Stirling.stirlingSeq, Stirling.stirlingSeq]
  push_cast
  rw [h5, h6, div_pow]
  have h8 : 0 < √(2*k:ℝ) := by positivity
  field_simp

theorem rat_tendsto : Tendsto rat atTop (𝓝 (1/√2)) := by
  have h1 := Stirling.tendsto_stirlingSeq_sqrt_pi
  have h2 : Tendsto (fun k : ℕ => 2*k) atTop atTop := tendsto_id.const_mul_atTop' (by norm_num)
  have hp : √π ≠ 0 := (Real.sqrt_pos.mpr pi_pos).ne'
  have h3 := h1.div ((h1.comp h2).const_mul √2) (by positivity)
  have e : √π/(√2*√π) = 1/√2 := by field_simp
  rw [e] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with k hk
  exact (rat_stirling hk).symm

theorem u_tendsto : Tendsto u atTop (𝓝 0) := by
  have h : Tendsto (fun k : ℕ => 1/√(k:ℝ)) atTop (𝓝 0) := by
    simp only [one_div]
    exact (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop
  refine squeeze_zero' (Eventually.of_forall fun k => (u_pos k).le) ?_ h
  filter_upwards [eventually_gt_atTop 0] with k hk using u_upper hk

theorem cen_tendsto : Tendsto cen atTop (𝓝 0) := by
  have h := u_tendsto.div rat_tendsto (by positivity)
  rw [zero_div] at h
  refine h.congr fun k => ?_
  simp only [Pi.div_apply]
  rw [u_rat]; field_simp [(rat_pos k).ne']

end OracleCount.WeakTrend
