module

public import RegularSecond.Counter.Defs
public import RegularSecond.Spline.Order
public import RegularSecond.Values.Steps

/-! # The relative scales of a resonant stage and a spline fit -/

open Set Filter Real
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Counter
open Values Spline

/-- Loose powers enclosing the number of spline intervals. -/
theorem cells_bounds {A c : ℝ} (ha : 0 < A) (hc : 0 < c) :
    ∀ᶠ N : ℕ in atTop, let J := ⌈c * (size A N:ℝ) ^ (1/4:ℝ)⌉₊
      0 < J ∧ Ord N (J:ℝ) 1 (5/6) ∧ Ord N (J:ℝ)⁻¹ 1 (-(2/3)) := by
  let a := 6 / A
  have ha' : 0 < a := by unfold a; positivity
  let b := c * (a + 1) ^ (1/4:ℝ) + 1
  let d := c * a ^ (1/4:ℝ)
  have hd : 0 < d := by unfold d; positivity
  filter_upwards [eventually_ge_atTop 1,
    ord_small b (by norm_num : (3/4:ℝ) < 5/6) one_pos,
    ord_small d⁻¹ (by norm_num : (-(3/4):ℝ) < -(2/3)) one_pos] with N hn hu hl
  let J := ⌈c * (size A N:ℝ) ^ (1/4:ℝ)⌉₊
  have h1 : (1:ℝ) ≤ N := by exact_mod_cast hn
  have h0 : (0:ℝ) < N := by linarith
  obtain ⟨l, u⟩ := size_bounds ha hn
  have hll : a * (N:ℝ) ^ 3 ≤ size A N := by unfold a; rw [div_mul_eq_mul_div]; exact l
  have huu : (size A N:ℝ) ≤ (a + 1) * (N:ℝ) ^ 3 := by
    unfold a; rw [add_mul, div_mul_eq_mul_div]; linarith [show (1:ℝ) ≤ (N:ℝ) ^ 3 from one_le_pow₀ h1]
  have hsize : 0 < (size A N:ℝ) := by exact lt_of_lt_of_le (by positivity) hll
  have e : ((N:ℝ) ^ 3) ^ (1/4:ℝ) = (N:ℝ) ^ (3/4:ℝ) := by
    rw [← rpow_natCast_mul h0.le]; norm_num
  have low : d * (N:ℝ) ^ (3/4:ℝ) ≤ J := by
    refine le_trans ?_ (Nat.le_ceil _)
    calc
      _ = c * (a * (N:ℝ)^3) ^ (1/4:ℝ) := by rw [mul_rpow ha'.le (by positivity), e]; unfold d; ring
      _ ≤ _ := by gcongr
  refine ⟨Nat.ceil_pos.mpr (by positivity), ⟨by positivity, hu _ ?_⟩,
    ⟨by positivity, hl _ (Ord.inv h0 hd low)⟩⟩
  refine ⟨by positivity, ?_⟩
  calc
    _ ≤ c * (size A N:ℝ) ^ (1/4:ℝ) + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    _ ≤ c * ((a+1) * (N:ℝ)^3) ^ (1/4:ℝ) + (N:ℝ) ^ (3/4:ℝ) := by
      have ht : 1 ≤ (N:ℝ) ^ (3/4:ℝ) := Real.one_le_rpow h1 (by norm_num)
      gcongr
    _ = _ := by rw [mul_rpow (by positivity) (by positivity), e]; unfold b; ring

theorem stage_orders {L : ℝ} (hL : 0 ≤ L) :
    ∀ᶠ N : ℕ in atTop, ∀ J : ℕ, Ord N (J:ℝ) 1 (5/6) → Ord N (J:ℝ)⁻¹ 1 (-(2/3)) →
      48 * (J:ℝ)^2 * (amp N + 1 / (N:ℝ)^5)^2 + 98 * (L / (J:ℝ))^2 ≤ 1 / N ∧
      2 * (1 / (N:ℝ)^5)^2 + 2 * (8 * amp N * N)^2 ≤ 1 / √N := by
  filter_upwards [eventually_ge_atTop 1, eventually_log_le 1
    (by norm_num : (0:ℝ) < 1/12) one_pos,
    ord_small (48 * 1 ^ 2 * ((1 * 1) + 1) ^ 2 + 98 * (L * 1) ^ 2)
      (by norm_num : (-(7/6):ℝ) < -1) one_pos,
    ord_small (2 * 1 ^ 2 + 2 * (8 * (1 * 1) * 1) ^ 2)
      (by norm_num : (-(5/6):ℝ) < -(1/2)) one_pos] with N hn hlog hb hs J hu hl
  have h1 : (1:ℝ) ≤ N := by exact_mod_cast hn
  have h0 : (0:ℝ) < N := by linarith
  have ht : Ord N (log N) 1 (1/12) := ⟨log_nonneg h1, by rwa [rpow_one] at hlog⟩
  have ham : Ord N (amp N) (1 * 1) (1/12 + -(3/2)) := by
    rw [amp, div_eq_mul_inv, ← rpow_neg h0.le]
    exact ht.mul h0 (Ord.self h0 _)
  have hi : Ord N (1 / (N:ℝ)^5) 1 (-5) := by
    rw [one_div, ← rpow_natCast, ← rpow_neg h0.le]; push_cast
    exact Ord.self h0 _
  constructor
  · rw [div_eq_mul_inv L, one_div (N:ℝ), ← rpow_neg_one (N:ℝ), ← one_mul ((N:ℝ) ^ (-1:ℝ))]
    apply hb
    refine Ord.add h1 (Ord.mul h0 (Ord.mul h0 (Ord.const (by norm_num)) (hu.pow h0 2))
      ((Ord.add (c := -(17/12)) h1 ham hi (by norm_num) (by norm_num)).pow h0 2))
      (Ord.mul h0 (Ord.const (by norm_num)) ((Ord.mul h0 (Ord.const hL) hl).pow h0 2))
      (by norm_num) (by norm_num)
  · rw [one_div (√(N:ℝ)), sqrt_eq_rpow, ← rpow_neg h0.le,
      ← one_mul ((N:ℝ) ^ (-(1/2):ℝ))]
    apply hs
    refine Ord.add h1 (Ord.mul h0 (Ord.const (by norm_num)) (hi.pow h0 2))
      (Ord.mul h0 (Ord.const (by norm_num))
        ((Ord.mul h0 (Ord.mul h0 (Ord.const (by norm_num)) ham) (Ord.base h0)).pow h0 2))
      (by norm_num) (by norm_num)
end OracleCount.RegularSecond.Counter
