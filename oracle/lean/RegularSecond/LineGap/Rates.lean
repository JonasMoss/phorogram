module

public import RegularSecond.LineFormula.Interface
public import RegularSecond.LineGap.Interface

/-! # The numbers, in powers of $x=n^{1/100}$ -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.LineGap

variable {f f' : ℝ → ℝ} {Ω : Set ℝ}

/-- x is large, n is its power, and the logarithm and the number of bins are in order. -/
structure Big (X x n l m : ℝ) : Prop where
  one : 1 ≤ X
  large : X ≤ x
  pow : n = x ^ 100
  log1 : 1 ≤ l
  log : X * l ≤ x
  low : x ^ 33 ≤ m
  high : m ≤ x ^ 34

theorem big_ev (hΩ : Ω ∈ lineDomains) (hf : LineH1 Ω f f') {X : ℝ} (hX : 1 ≤ X) :
    ∀ᶠ n : ℕ in atTop, ∃ x : ℝ, Big X x n (Real.log n) (lineCount f' n) := by
  have hA := LineH1.slope_pos hΩ hf
  set A := ∫ x, f' x ^ 2 with hAd
  have hx : Tendsto (fun n : ℕ => (n:ℝ) ^ (1 / 100 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  have hl := (isLittleO_log_rpow_atTop (show (0:ℝ) < 1 / 100 by norm_num)).bound
    (show 0 < X⁻¹ by positivity)
  filter_upwards [hx.eventually_ge_atTop (max X (max (6 / A) A)),
    tendsto_natCast_atTop_atTop.eventually hl, eventually_ge_atTop 3] with n h1 h2 h3
  have hn3 : (3:ℝ) ≤ n := by exact_mod_cast h3
  have hn : (0:ℝ) < n := by linarith
  set x := (n:ℝ) ^ (1 / 100 : ℝ) with hxd
  have a1 : X ≤ x := (le_max_left _ _).trans h1
  have a2 : 6 / A ≤ x := (le_max_left _ _).trans ((le_max_right _ _).trans h1)
  have a3 : A ≤ x := (le_max_right _ _).trans ((le_max_right _ _).trans h1)
  have hx1 : 1 ≤ x := hX.trans a1
  have hpow : (n:ℝ) = x ^ 100 := by
    rw [hxd, ← rpow_natCast, ← rpow_mul hn.le]; norm_num
  have hl1 : 1 ≤ Real.log n := by
    rw [le_log_iff_exp_le hn]; linarith [exp_one_lt_d9]
  have hcube := LineH1.count_cube hΩ hf n
  rw [← hAd, hpow] at hcube
  have hm0 : 0 ≤ lineCount f' n := by unfold lineCount; positivity
  refine ⟨x, hX, a1, hpow, hl1, ?_, ?_, ?_⟩
  · rw [Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg (by positivity)] at h2
    calc X * Real.log n ≤ X * (X⁻¹ * x) := by gcongr
      _ = x := by field_simp
  · refine le_of_pow_le_pow_left₀ three_ne_zero hm0 ?_
    rw [hcube, le_div_iff₀ (by norm_num)]
    rw [div_le_iff₀ hA] at a2
    calc (x ^ 33) ^ 3 * 6 = x ^ 99 * 6 := by ring
      _ ≤ x ^ 99 * (x * A) := by gcongr
      _ = _ := by ring
  · refine le_of_pow_le_pow_left₀ three_ne_zero (by positivity) ?_
    rw [hcube, div_le_iff₀ (by norm_num)]
    calc A * x ^ 100 ≤ x * x ^ 100 := by gcongr
      _ = x ^ 101 * 1 := by ring
      _ ≤ x ^ 101 * (x * 6) := by gcongr; linarith
      _ = _ := by ring

section
variable {X x n l m : ℝ}

theorem Big.x1 (h : Big X x n l m) : 1 ≤ x := h.one.trans h.large

theorem Big.m1 (h : Big X x n l m) : x ≤ m := (le_self_pow₀ h.x1 (by norm_num)).trans h.low

/-- A constant times a power is at most a larger power. -/
theorem Big.pw (h : Big X x n l m) {K : ℝ} (hK : K ≤ X) {a b : ℕ} (hab : a + 1 ≤ b) :
    K * x ^ a ≤ x ^ b := by
  have := h.x1
  calc K * x ^ a ≤ x * x ^ a := by gcongr; exact hK.trans h.large
    _ = x ^ (a + 1) := by ring
    _ ≤ _ := pow_le_pow_right₀ this hab

theorem Big.sqrt_m (h : Big X x n l m) : x ^ 16 ≤ √m ∧ √m ≤ x ^ 17 := by
  have h1 := h.x1
  constructor
  · refine le_sqrt_of_sq_le (le_trans ?_ h.low)
    rw [← pow_mul]; exact pow_le_pow_right₀ h1 (by norm_num)
  · refine sqrt_le_iff.2 ⟨by positivity, h.high.trans (le_of_eq (by ring))⟩

/-- The error of the comparison of the loss with the mesh is below the width of the ties. -/
theorem Big.error (h : Big X x n l m) {w W R r F η : ℝ} (hη : 0 < η) (hw : 0 ≤ w) (hF : 0 ≤ F)
    (hW0 : 0 ≤ W) (hW : W ≤ w * m) (hR : R = n ^ 5) (hr : r ≤ x ^ 52)
    (hX1 : 4 * F * w * (w + 2) ≤ X) (hX2 : (44 + 14 * w) / η ≤ X) :
    2 * m / n ^ 2 * (2 * (4 * x ^ 47 * (x ^ 35 + x)) + 2 * (r *
      (x ^ 20 + 2 * W * (2 * (F * ((W + 2) / R)) * x ^ 35) + x)) + 2 * W * (2 * x ^ 35 * x + x ^ 2)) +
      1 / R / n ^ 2 * (2 * W * (x ^ 35) ^ 2) ≤ η * (√m / (n * √l)) := by
  have hx := h.x1
  have hx0 : 0 < x := by linarith
  have hm : 1 ≤ m := hx.trans h.m1
  have hm0 : 0 < m := by linarith
  have hn : 0 < n := by rw [h.pow]; positivity
  have hWx : W ≤ w * x ^ 34 := hW.trans (by gcongr; exact h.high)
  have hW2 : W + 2 ≤ (w + 2) * x ^ 34 := by
    have : 1 ≤ x ^ 34 := one_le_pow₀ hx
    linarith
  have hR0 : 0 < R := by rw [hR]; positivity
  have hl0 : 0 < l := by linarith [h.log1]
  -- the three terms
  have p1 : x ≤ x ^ 35 := le_self_pow₀ hx (by norm_num)
  have p2 : x ≤ x ^ 20 := le_self_pow₀ hx (by norm_num)
  have t1 : 2 * (4 * x ^ 47 * (x ^ 35 + x)) ≤ 16 * x ^ 82 := by
    calc _ ≤ 2 * (4 * x ^ 47 * (x ^ 35 + x ^ 35)) := by gcongr
      _ = _ := by ring
  have t2' : 2 * W * (2 * (F * ((W + 2) / R)) * x ^ 35) ≤ x ^ 20 := by
    calc _ ≤ 2 * (w * x ^ 34) * (2 * (F * ((w + 2) * x ^ 34 / R)) * x ^ 35) := by gcongr
      _ = 4 * F * w * (w + 2) * x ^ 103 / x ^ 500 := by rw [hR, h.pow]; ring
      _ ≤ x ^ 104 / x ^ 500 := by gcongr; exact h.pw hX1 (by norm_num)
      _ ≤ 1 := by rw [div_le_one (by positivity)]; exact pow_le_pow_right₀ hx (by norm_num)
      _ ≤ _ := one_le_pow₀ hx
  have t2 : 2 * (r * (x ^ 20 + 2 * W * (2 * (F * ((W + 2) / R)) * x ^ 35) + x)) ≤ 6 * x ^ 82 := by
    calc _ ≤ 2 * (x ^ 52 * (x ^ 20 + x ^ 20 + x ^ 20)) := by gcongr
      _ = 6 * x ^ 72 := by ring
      _ ≤ _ := by gcongr; norm_num
  have t3 : 2 * W * (2 * x ^ 35 * x + x ^ 2) ≤ 6 * w * x ^ 82 := by
    have : x ^ 2 ≤ x ^ 36 := pow_le_pow_right₀ hx (by norm_num)
    calc _ ≤ 2 * (w * x ^ 34) * (2 * x ^ 35 * x + x ^ 36) := by gcongr
      _ = 6 * w * x ^ 70 := by ring
      _ ≤ _ := by gcongr; norm_num
  have t4 : 1 / R / n ^ 2 * (2 * W * (x ^ 35) ^ 2) ≤ 2 * w * (m * x ^ 82 / n ^ 2) := by
    calc _ ≤ 1 / R / n ^ 2 * (2 * (w * m) * (x ^ 35) ^ 2) := by gcongr
      _ = 2 * w * (m * x ^ 70 / n ^ 2) * (1 / R) := by ring
      _ ≤ 2 * w * (m * x ^ 82 / n ^ 2) * 1 := by
          gcongr
          · norm_num
          · rw [one_div]; refine inv_le_one_of_one_le₀ ?_
            rw [hR, h.pow]; exact one_le_pow₀ (one_le_pow₀ hx)
      _ = _ := by ring
  have hs := h.sqrt_m.2
  have hsl : √l ≤ l := by
    rw [sqrt_le_iff]; exact ⟨hl0.le, by nlinarith [h.log1]⟩
  have hsl0 : 0 < √l := by positivity
  have key : (44 + 14 * w) * (m * x ^ 82 / n ^ 2) ≤ η * (√m / (n * √l)) := by
    rw [mul_div_assoc', mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    have k1 : (44 + 14 * w) * √l ≤ η * x := by
      calc _ ≤ (44 + 14 * w) * l := by gcongr
        _ = η * ((44 + 14 * w) / η * l) := by field_simp
        _ ≤ η * (X * l) := by gcongr
        _ ≤ _ := by gcongr; exact h.log
    have k2 : √m * √m = m := mul_self_sqrt hm0.le
    calc _ = ((44 + 14 * w) * √l) * (√m * √m) * x ^ 82 * n := by rw [k2]; ring
      _ ≤ (η * x) * (√m * x ^ 17) * x ^ 82 * n := by gcongr
      _ = η * √m * (x ^ 100 * n) := by ring
      _ = _ := by rw [← h.pow]; ring
  refine le_trans ?_ key
  calc _ ≤ 2 * m / n ^ 2 * (16 * x ^ 82 + 6 * x ^ 82 + 6 * w * x ^ 82) +
        2 * w * (m * x ^ 82 / n ^ 2) := by gcongr
    _ = _ := by ring

end

end OracleCount.RegularSecond.LineGap
