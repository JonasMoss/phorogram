module
public import RegularSecond.LineGap.NearTie

/-! # Margins at inverse-width distances down to n^(-1/8)

Write x = n^(1/100). The error of the conditional comparison, measured
in units of the gap scale, is O(√(log n) / x¹³). At the minimum distance
ε we still have ε x¹³ ≥ √x, so the error fits into τ ε for any fixed
τ > 0. This permits uniformity even when the tie tolerance goes to zero. -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.LineGap
open Noise

variable {f f' : ℝ → ℝ} {Ω : Set ℝ} {n : ℕ} {𝒢 : Set (ℝ × ℝ)}

variable {X x N l m ε η τ B c C w : ℝ}

theorem Big.dist_mul (h : Big X x N l m) (hε : N ^ (-(1/8):ℝ) ≤ ε) :
    √x ≤ ε * x ^ 13 := by
  have hx := h.x0
  have hN := h.n0
  have h1 : N ^ (-(1/8):ℝ) * x ^ 13 = √x := by
    rw [h.pow,← rpow_natCast_mul hx.le,← rpow_natCast,← rpow_add hx,Real.sqrt_eq_rpow]
    norm_num
  exact h1.ge.trans (mul_le_mul_of_nonneg_right hε (by positivity))

theorem Big.dist_inv (h : Big X x N l m) (hε : N ^ (-(1/8):ℝ) ≤ ε) :
    1 / ε ≤ x ^ 13 := by
  have := h.n0
  have hp : 0 < ε := lt_of_lt_of_le (by positivity) hε
  rw [div_le_iff₀ hp,mul_comm]
  exact (one_le_sqrt.2 h.x1).trans (h.dist_mul hε)

theorem Big.cell_dist (h : Big X x N l m) (hε : N ^ (-(1/8):ℝ) ≤ ε)
    (hb : 0 ≤ B) (hB : 2*B+1 ≤ X) :
    B / (ε/2) + 1 ≤ x ^ 16 := by
  have ht := h.x1
  calc _ = 2*B * (1/ε) + 1 := by ring
    _ ≤ 2*B * x ^ 13 + x ^ 13 := add_le_add
      (mul_le_mul_of_nonneg_left (h.dist_inv hε) (by positivity)) (one_le_pow₀ ht)
    _ = (2*B+1) * x ^ 13 := by ring
    _ ≤ _ := h.pw hB (by norm_num)

theorem Big.tie_dist (h : Big X x N l m) (hε : N ^ (-(1/8):ℝ) ≤ ε)
    (hη : 0 < η) (ht : 0 < τ) (hw : 0 ≤ w) (hw' : ((44+14*w)/τ)^2 ≤ X) :
    (44+14*w) * √l ≤ (2*η + τ*ε) * x ^ 13 := by
  have hl := h.l0
  have hx := h.x0
  have he : 0 < ε := lt_of_lt_of_le (by have := h.n0; positivity) hε
  have hk : (44+14*w)/τ * √l ≤ √x := by
    refine le_sqrt_of_sq_le ?_
    rw [mul_pow,sq_sqrt hl.le]
    exact h.Kl hw'
  calc _ = τ * ((44+14*w)/τ * √l) := by field_simp
    _ ≤ τ * (ε * x ^ 13) := mul_le_mul_of_nonneg_left (hk.trans (h.dist_mul hε)) ht.le
    _ = τ*ε * x ^ 13 := by ring
    _ ≤ _ := by gcongr; exact le_add_of_nonneg_left (by positivity)

theorem Big.cluster_dist (h : Big X x N l m) (hε : N ^ (-(1/8):ℝ) ≤ ε)
    (hc : 0 < c) (hC : 0 < C) (hk : 76800*C / min 1 c ≤ X) :
    16*C / (min 1 c * (ε/2/4) / 2) ≤ x ^ 16 ∧
    4800*C / (min 1 c * (ε/2/4) / 2) * l ≤ x ^ 16 := by
  have hm : 0 < min 1 c := by positivity
  have he : 0 < ε := lt_of_lt_of_le (by have := h.n0; positivity) hε
  have hx := h.x1
  suffices h1 : 4800*C / (min 1 c * (ε/2/4) / 2) * l ≤ x ^ 16 by
    refine ⟨le_trans ?_ h1,h1⟩
    refine le_trans ?_ (le_mul_of_one_le_right (by positivity) h.log1)
    gcongr; norm_num
  have hl := h.l0
  calc _ = (76800*C / min 1 c * l) * (1/ε) := by field_simp; ring
    _ ≤ x * x ^ 13 := by gcongr; exact h.Kl hk; exact h.dist_inv hε
    _ = x ^ 14 := by ring
    _ ≤ _ := pow_le_pow_right₀ hx (by norm_num)

end OracleCount.RegularSecond.LineGap
