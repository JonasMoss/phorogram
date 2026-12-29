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

end OracleCount.GridCone
