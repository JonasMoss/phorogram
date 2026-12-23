module

public import Tolerance.CalmCells
public import Tolerance.WideVisit
import Mathlib.Tactic

/-! # The sums over the depths

Two bounds for the sums of √(2^N) μ^(17/100) with μ = min(1, M 8^-N): the first one is of the order
h^(-1/2) if M is of the order h^-3, the second one does not depend on M. -/

open Set Real OracleCount.Dyadic OracleCount.GridH1
noncomputable section
@[expose] public section
namespace OracleCount.Tolerance
variable {μ C h : ℝ} {n Q N : ℕ}

theorem root_cube (hC : 0 < C) (hh : 0 < h) : (C/h^3)^(1/6:ℝ) = C^(1/6:ℝ)*(1/√h) := by
  have : (h^3)^(1/6:ℝ) = √h := by
    rw [← rpow_natCast, ← rpow_mul hh.le, sqrt_eq_rpow]; norm_num
  rw [div_rpow hC.le (by positivity), this]; ring

/-- The sum over all depths. -/
theorem depth_sum (hC : 1 ≤ C) (hh : 0 < h) (hQ : (2:ℝ)^Q ≤ n) :
    ∑ N ∈ Finset.range Q, √((2:ℝ)^N)*(min 1 (C/h^3/8^N))^(17/100:ℝ) ≤
      (6+tailSum)*C^(1/6:ℝ)*min (1/√h) (√n) := by
  have hC0 : 0 < C := by linarith
  have hc : 1 ≤ C^(1/6:ℝ) := one_le_rpow hC (by norm_num)
  have ht := tailSum_nonneg
  rcases min_choice (1/√h) (√(n:ℝ)) with h1 | h1
  · rw [h1]
    refine (rough_sum (by positivity) Q).trans (le_of_eq ?_)
    rw [root_cube hC0 hh]; ring
  · rw [h1]
    refine (Finset.sum_le_sum (g := fun N => √((2:ℝ)^N)) fun N _ => mul_le_of_le_one_right
      (sqrt_nonneg _) (rpow_le_one (by positivity) (min_le_left _ _) (by norm_num))).trans ?_
    refine (geometric_sqrt Q).trans ?_
    have h2 : √((2:ℝ)^Q) ≤ √n := sqrt_le_sqrt hQ
    calc 3*√((2:ℝ)^Q) ≤ 3*1*√n := by linarith
      _ ≤ (6+tailSum)*C^(1/6:ℝ)*√n := by gcongr; linarith

/-- The logarithm is absorbed by a small power. -/
theorem skip_power (h0 : 0 < μ) (h1 : μ ≤ 1) :
    ((skip (μ^2):ℝ)+1)*μ^(17/100:ℝ) ≤ 602*μ^(1/6:ℝ) := by
  have h2 : 0 ≤ log (1/μ^2) := log_nonneg (by
    rw [le_div_iff₀ (by positivity), one_mul]; exact pow_le_one₀ h0.le h1)
  have h3 : (skip (μ^2):ℝ) ≤ log (1/μ^2) + 1 := (Nat.ceil_lt_add_one h2).le
  have h4 : log (1/μ^2) = 2*log (1/μ) := by
    rw [one_div, one_div, log_inv, log_inv, log_pow]; push_cast; ring
  have h5 := log_le_rpow_div (x := 1/μ) (by positivity) (show (0:ℝ) < 1/300 by norm_num)
  have h6 : (1/μ)^(1/300:ℝ)*μ^(17/100:ℝ) = μ^(1/6:ℝ) := by
    rw [one_div μ, inv_rpow h0.le, ← rpow_neg h0.le, ← rpow_add h0]; norm_num
  have h7 : 1 ≤ (1/μ)^(1/300:ℝ) :=
    one_le_rpow (by rw [le_div_iff₀ h0]; linarith) (by norm_num)
  have h8 : (skip (μ^2):ℝ)+1 ≤ 602*(1/μ)^(1/300:ℝ) := by
    rw [h4] at h3
    linarith
  calc _ ≤ 602*(1/μ)^(1/300:ℝ)*μ^(17/100:ℝ) := by gcongr
    _ = _ := by rw [mul_assoc, h6]

/-- The last depth. -/
theorem depth_last (hC : 1 ≤ C) (hh : 0 < h) (hN : (2:ℝ)^N ≤ n) :
    ((skip ((min 1 (C/h^3/8^N))^2):ℝ)+1)*(√((2:ℝ)^N)*(min 1 (C/h^3/8^N))^(17/100:ℝ)) ≤
      602*C^(1/6:ℝ)*min (1/√h) (√n) := by
  have hC0 : 0 < C := by linarith
  have hc : 1 ≤ C^(1/6:ℝ) := one_le_rpow hC (by norm_num)
  set μ := min 1 (C/h^3/8^N) with hμ
  have h0 : 0 < μ := by positivity
  have h1 : μ ≤ 1 := min_le_left _ _
  have h2 := mul_le_mul_of_nonneg_left (skip_power h0 h1) (sqrt_nonneg ((2:ℝ)^N))
  have h3 : √((2:ℝ)^N)*μ^(1/6:ℝ) ≤ C^(1/6:ℝ)*min (1/√h) (√n) := by
    rcases min_choice (1/√h) (√(n:ℝ)) with h4 | h4
    · rw [h4, ← root_cube hC0 hh]
      have h5 : ((8:ℝ)^N)^(1/6:ℝ) = √((2:ℝ)^N) := by
        rw [show (8:ℝ) = 2^3 by norm_num, ← pow_mul, mul_comm, pow_mul, ← rpow_natCast,
          ← rpow_mul (by positivity), sqrt_eq_rpow]
        norm_num
      calc √((2:ℝ)^N)*μ^(1/6:ℝ) ≤ √((2:ℝ)^N)*(C/h^3/8^N)^(1/6:ℝ) := by
            gcongr; exact min_le_right _ _
        _ = _ := by
            rw [div_rpow (by positivity) (by positivity), h5]
            field_simp
    · rw [h4]
      calc √((2:ℝ)^N)*μ^(1/6:ℝ) ≤ √n*1 :=
            mul_le_mul (sqrt_le_sqrt hN) (rpow_le_one h0.le h1 (by norm_num)) (by positivity)
              (sqrt_nonneg _)
        _ ≤ _ := by rw [mul_comm]; gcongr
  linarith

/-- The number of levels next to the leaves is at most of the order of the depth. -/
theorem skip_depth (hC : 1 ≤ C) (hh : 0 < h) (hh1 : h ≤ 1) :
    (skip ((min 1 (C/h^3/8^N))^2):ℝ)+1 ≤ 5*((N:ℝ)+1) := by
  set μ := min 1 (C/h^3/8^N) with hμ
  have hC0 : 0 < C := by linarith
  have h0 : 0 < μ := by positivity
  have h1 : 1/8^N ≤ μ := by
    refine le_min ((div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num))) ?_
    gcongr
    rw [le_div_iff₀ (by positivity), one_mul]
    exact (pow_le_one₀ hh.le hh1).trans hC
  have h2 : 0 ≤ log (1/μ^2) := log_nonneg (by
    rw [le_div_iff₀ (by positivity), one_mul]; exact pow_le_one₀ h0.le (min_le_left _ _))
  have h3 : (skip (μ^2):ℝ) ≤ log (1/μ^2) + 1 := (Nat.ceil_lt_add_one h2).le
  have h4 : 1/μ^2 ≤ 2^(6*N) := by
    rw [div_le_iff₀ (by positivity)]
    have h5 := pow_le_pow_left₀ (by positivity) h1 2
    calc (1:ℝ) = 2^(6*N)*(1/8^N)^2 := by
          rw [one_div_pow, ← pow_mul, show (8:ℝ) = 2^3 by norm_num, ← pow_mul,
            show 3*(N*2) = 6*N by ring]
          field_simp
      _ ≤ _ := by gcongr
  have h5 := log_le_log (by positivity) h4
  rw [log_pow] at h5
  push_cast at h5
  have h6 := log_two_lt_d9
  have h7 : (0:ℝ) ≤ N := Nat.cast_nonneg N
  nlinarith

end OracleCount.Tolerance
