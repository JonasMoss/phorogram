module

public import RegularSecond.GoalsLine
public import RegularSecond.Select.Menu

open MeasureTheory Filter Real
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond

/-- A polynomial improvement over the usual scale absorbs the finite-list
deviation and the contribution of a bad event of probability O(1/n). -/
theorem list_rate {f f' : ℝ → ℝ} {c : ℝ} (hc : 0 < c) (C K : ℝ) :
    ∀ᶠ n : ℕ in atTop, (n:ℝ) ^ (-(5/6) + c/2) + (C * lineScale f f' n + K / n) ≤
      (n:ℝ) ^ (-(5/6) + c) := by
  let a := ((∫ x, f' x ^ 2) / 6) ^ (1/3 : ℝ)
  let b := √(∫ x, f x ^ 2)
  have ha : 0 ≤ a := by unfold a; positivity
  have hb : 0 ≤ b := sqrt_nonneg _
  filter_upwards [eventually_ge_atTop 1, eventually_log_le 1 hc one_pos,
    (tendsto_natCast_rpow (show (0:ℝ) < 2/3 by norm_num)).eventually_ge_atTop a,
    (tendsto_natCast_rpow (half_pos hc)).eventually_ge_atTop (1 + (|C| * b * √a + |K|))]
    with n hn hl hlarge hconst
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  rw [rpow_one, one_mul] at hl
  have hm : lineCount f' n = a * (n:ℝ) ^ (1/3:ℝ) := by
    rw [lineCount, show (∫ x, f' x ^ 2) * n / 6 = ((∫ x, f' x ^ 2) / 6) * n by ring,
      Real.mul_rpow (by positivity) hn0.le]
  have hm0 : 0 ≤ lineCount f' n := by rw [hm]; positivity
  have hm1 : lineCount f' n ≤ n := by
    rw [hm]
    calc
      _ ≤ (n:ℝ) ^ (2/3:ℝ) * (n:ℝ) ^ (1/3:ℝ) := by gcongr
      _ = _ := by rw [← rpow_add hn0]; norm_num
  have hlog : log (lineCount f' n) ≤ (n:ℝ) ^ c := by
    rcases hm0.eq_or_lt with h|h
    · rw [← h, log_zero]; positivity
    exact (log_le_log h hm1).trans hl
  have hs : lineScale f f' n ≤ b * √a * (n:ℝ) ^ (-(5/6) + c/2) := by
    unfold lineScale
    calc
      _ ≤ b * √(lineCount f' n * (n:ℝ) ^ c) / n := by unfold b; gcongr
      _ = _ := by
        rw [hm, mul_assoc a, ← rpow_add hn0, sqrt_mul ha, sqrt_eq_rpow ((n:ℝ) ^ _),
          ← rpow_mul hn0.le, ← mul_assoc, mul_div_assoc,
          ← Real.rpow_sub_one hn0.ne']
        ring_nf
  have hk : K / (n:ℝ) ≤ |K| * (n:ℝ) ^ (-(5/6) + c/2) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg_one]
    exact mul_le_mul (le_abs_self _) (rpow_le_rpow_of_exponent_le hn1 (by linarith))
      (by positivity) (abs_nonneg _)
  have hs0 : 0 ≤ lineScale f f' n := by unfold lineScale; positivity
  calc
    _ ≤ (n:ℝ) ^ (-(5/6) + c/2) + (|C| * (b * √a * (n:ℝ) ^ (-(5/6) + c/2)) +
        |K| * (n:ℝ) ^ (-(5/6) + c/2)) := by
          exact add_le_add le_rfl (add_le_add (mul_le_mul (le_abs_self _) hs hs0 (abs_nonneg _)) hk)
    _ = (1 + (|C| * b * √a + |K|)) * (n:ℝ) ^ (-(5/6) + c/2) := by ring
    _ ≤ (n:ℝ) ^ (c/2) * (n:ℝ) ^ (-(5/6) + c/2) := by gcongr
    _ = _ := by rw [← rpow_add hn0]; ring_nf
