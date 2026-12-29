module
public import GridCounts.ConeFit
import Mathlib.Tactic

/-! # Changing the slope and price on the reference path

For oracle/notes/ratio-one-general.md, §5, Step 2, (5.2)–(5.3). Scaling
the centered path by the absolute slope ratio and the price by its square
preserves every optimal chain, including ties.
-/

noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {S : Set ℝ} {W q : ℝ → ℝ} {s σ p : ℝ} {x y : ℕ → ℝ} {n m : ℕ}

private lemma linear_bias (s a b : ℝ) :
    targetBias (fun t => s * t) a b = s ^ 2 * targetBias id a b := by
  unfold targetBias bias average
  simp only [id_eq, intervalIntegral.integral_const_mul, mul_div_assoc, ← mul_sub, mul_pow]

theorem fee_scale_slope (W : ℝ → ℝ) (p a b σ : ℝ) (hs : s ≠ 0) :
    fee (|σ / s| • W) (fun t => σ * t) ((σ / s) ^ 2 * p) a b =
      (σ / s) ^ 2 * fee W (fun t => s * t) p a b := by
  simp only [fee, energy, Pi.smul_apply, smul_eq_mul, linear_bias, ← mul_sub,
    mul_pow, sq_abs]
  field_simp

theorem pathCost_scale_slope (W : ℝ → ℝ) (p σ : ℝ) (hs : s ≠ 0) (x : ℕ → ℝ) (i j : ℕ) :
    pathCost (fee (|σ / s| • W) (fun t => σ * t) ((σ / s) ^ 2 * p)) x i j =
      (σ / s) ^ 2 * pathCost (fee W (fun t => s * t) p) x i j := by
  unfold pathCost
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => fee_scale_slope W p _ _ σ hs

/-- The original and rescaled problems have exactly the same minimizers. -/
theorem bestPath_scale_slope (hs : s ≠ 0) (hσ : σ ≠ 0) :
    BestPath S (fee W (fun t => s * t) p) x n ↔
      BestPath S (fee (|σ / s| • W) (fun t => σ * t) ((σ / s) ^ 2 * p)) x n := by
  have hc : 0 < (σ / s) ^ 2 := sq_pos_of_ne_zero (div_ne_zero hσ hs)
  constructor
  · intro hx
    refine ⟨hx.mem, hx.inc, ?_⟩
    intro y m hl hr hm hi
    rw [pathCost_scale_slope W p σ hs, pathCost_scale_slope W p σ hs]
    exact mul_le_mul_of_nonneg_left (hx.best y m hl hr hm hi) hc.le
  · intro hx
    refine ⟨hx.mem, hx.inc, ?_⟩
    intro y m hl hr hm hi
    have h := hx.best y m hl hr hm hi
    rwa [pathCost_scale_slope W p σ hs, pathCost_scale_slope W p σ hs,
      mul_le_mul_iff_right₀ hc] at h

theorem fee_path_price (W q : ℝ → ℝ) (p : ℝ) (x : ℕ → ℝ) (n : ℕ) :
    pathCost (fee W q p) x 0 n = pathCost (fee W q 0) x 0 n + n * p := by
  simp only [pathCost, fee, add_zero, Finset.sum_add_distrib, Finset.sum_const,
    Nat.card_Ico, tsub_zero, nsmul_eq_mul]

/-- A strict price increase cannot increase the number of bins, even if
the optimal paths at either price are not unique. -/
theorem BestPath.count_antitone {r : ℝ} (hx : BestPath S (fee W q p) x n)
    (hy : BestPath S (fee W q r) y m) (hl : x 0 = y 0) (hr : x n = y m)
    (hp : p < r) : m ≤ n := by
  have h₁ := hx.best y m hl.symm hr.symm hy.mem hy.inc
  have h₂ := hy.best x n hl hr hx.mem hx.inc
  rw [fee_path_price W q _ x, fee_path_price W q _ y] at h₁ h₂
  by_contra! h
  have h' : (n : ℝ) < m := by exact_mod_cast h
  linarith only [h₁, h₂, mul_pos (sub_pos.mpr hp) (sub_pos.mpr h')]

private lemma slope_ratio_lt_two (hs : |s / σ - 1| ≤ 1 / 4) :
    s ≠ 0 ∧ (σ / s) ^ 2 < 2 := by
  have h : 3 / 4 ≤ s / σ := by linarith [(abs_le.mp hs).1]
  have h' : 0 < s / σ := by linarith
  have hi : (s / σ)⁻¹ ≤ 4 / 3 :=
    (inv_le_iff_one_le_mul₀ h').mpr (by linarith)
  refine ⟨fun h₀ => ?_, ?_⟩
  · simp [h₀] at h'
  · rw [← inv_div]
    exact (pow_le_pow_left₀ (inv_pos.mpr h').le hi 2).trans_lt (by norm_num)

/-- At positive price, doubling the price on the rescaled path gives a lower bound on the count. -/
theorem BestPath.scale_count_pos (hx : BestPath S (fee W (fun t => s * t) p) x n)
    (hy : BestPath S (fee (|σ / s| • W) (fun t => σ * t) (2 * p)) y m)
    (hl : x 0 = y 0) (hr : x n = y m) (hp : 0 < p)
    (hσ : σ ≠ 0) (hs : |s / σ - 1| ≤ 1 / 4) : m ≤ n := by
  obtain ⟨hs', hc⟩ := slope_ratio_lt_two hs
  exact ((bestPath_scale_slope hs' hσ).mp hx).count_antitone hy hl hr
    (mul_lt_mul_of_pos_right hc hp)

/-- Doubling a positive subsidy on the rescaled path gives an upper bound on the count. -/
theorem BestPath.scale_count_neg (hx : BestPath S (fee W (fun t => s * t) (-p)) x n)
    (hy : BestPath S (fee (|σ / s| • W) (fun t => σ * t) (-2 * p)) y m)
    (hl : x 0 = y 0) (hr : x n = y m) (hp : 0 < p)
    (hσ : σ ≠ 0) (hs : |s / σ - 1| ≤ 1 / 4) : n ≤ m := by
  obtain ⟨hs', hc⟩ := slope_ratio_lt_two hs
  refine hy.count_antitone ((bestPath_scale_slope hs' hσ).mp hx) hl.symm hr.symm ?_
  rw [neg_mul, mul_neg]
  exact neg_lt_neg (mul_lt_mul_of_pos_right hc hp)

end OracleCount.GridCone
