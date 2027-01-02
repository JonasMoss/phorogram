module

public import RegularSecond.Formula.Window
public import RegularSecond.Select.Scales

/-! # The level $\sqrt{\frac43\log N/\log m_0}$ and the scales (0) -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Formula
open Noise

variable {f f' : ℝ → ℝ} {n m : ℕ} {b N N' : ℝ}

/-- The maximum of N of the variables, in units of γ_n, for $b=m_0$. -/
def lev (b N : ℝ) : ℝ := √(4 / 3 * (log N / log b))

theorem lev_nonneg (b N : ℝ) : 0 ≤ lev b N := sqrt_nonneg _

theorem lev_le {x : ℝ} (hb : 0 < log b) (hx : 0 ≤ x) (h : 4 / 3 * log N ≤ x ^ 2 * log b) :
    lev b N ≤ x := by
  refine sqrt_le_iff.mpr ⟨hx, ?_⟩
  rw [← mul_div_assoc, div_le_iff₀ hb]; exact h

/-- Log N grows by at most $\frac34x^2\log b$: the level grows by at most x. -/
theorem lev_add {x : ℝ} (hb : 0 < log b) (hx : 0 ≤ x) (hN : 0 ≤ log N')
    (h : log N ≤ log N' + 3 / 4 * x ^ 2 * log b) : lev b N ≤ lev b N' + x := by
  refine sqrt_le_iff.mpr ⟨by have := lev_nonneg b N'; positivity, ?_⟩
  have h1 : lev b N' ^ 2 = 4 / 3 * (log N' / log b) := sq_sqrt (by positivity)
  have h2 : log N / log b ≤ log N' / log b + 3 / 4 * x ^ 2 := by
    rw [div_le_iff₀ hb, add_mul, div_mul_cancel₀ _ hb.ne']; exact h
  nlinarith [mul_nonneg (lev_nonneg b N') hx]

theorem lev_mono (hb : 0 < log b) (hN : 1 ≤ N) (h : N ≤ N') : lev b N ≤ lev b N' := by
  refine sqrt_le_sqrt ?_
  have := log_le_log (by linarith) h
  gcongr

/-- **(0)** -/
theorem lev_scale (hn : 0 < n) (hb : 1 < bestCount f' n) (hN : 1 ≤ N) :
    √(vol f f' n / 3) * gLevel N = lev (bestCount f' n) N * unitScale f f' n := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  set b := bestCount f' n
  have hb0 : 0 < b := by linarith
  have hlb : 0 < log b := log_pos hb
  have hlN : 0 ≤ log N := log_nonneg hN
  have hq : 0 ≤ ∫ x in (0:ℝ)..1, f x ^ 2 :=
    intervalIntegral.integral_nonneg zero_le_one fun _ _ => sq_nonneg _
  have e : unitScale f f' n = √((∫ x in (0:ℝ)..1, f x ^ 2) * (b * log b) / n ^ 2) := by
    rw [unitScale, sqrt_div (by positivity), sqrt_mul hq, sqrt_sq hn'.le]
  rw [e, gLevel, lev, ← sqrt_mul (by unfold vol; positivity), ← sqrt_mul (by positivity)]
  congr 1
  unfold vol
  change 2 * _ * (b / _) / 3 * _ = _
  field_simp
  ring

/-- Constants for all large n. -/
theorem scale_facts (hf : UnitH1 f f') (R : ℝ) : ∀ᶠ n : ℕ in atTop, 0 < n ∧ 1 < bestCount f' n ∧
    R ≤ bestCount f' n ∧ R ≤ log (bestCount f' n) ∧ 0 < unitScale f f' n ∧ 0 < vol f f' n := by
  have hb := best_tendsto hf
  filter_upwards [eventually_gt_atTop 0, hb.eventually_gt_atTop 1, hb.eventually_ge_atTop R,
    (tendsto_log_atTop.comp hb).eventually_ge_atTop R, unitScale_pos hf, vol_pos hf]
    with n h1 h2 h3 h4 h5 h6 using ⟨h1, h2, h3, h4, h5, h6⟩

/-- Operator norms O(1/n) are small against $\sqrt V/\sqrt{\log m_0}$. -/
theorem op_small (hf : UnitH1 f f') {q ε : ℝ} (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop,
    q / n * gLevel (3 * bestCount f' n) ≤ ε * √(vol f f' n / 3) := by
  have hb := best_tendsto hf
  have hQ : 0 < ∫ x in (0:ℝ)..1, f x ^ 2 := by rw [← l2_sq]; exact pow_pos (l2_pos hf) 2
  set Q := ∫ x in (0:ℝ)..1, f x ^ 2 with hQd
  have hR : 0 < 3 * (q ^ 2 + 1) / (ε ^ 2 * Q) := by positivity
  have h3 := (hb.const_mul_atTop (show (0:ℝ) < 3 by norm_num)).eventually
    (isLittleO_log_id_atTop.bound (show 0 < 1 / (3 * (3 * (q ^ 2 + 1) / (ε ^ 2 * Q))) by positivity))
  filter_upwards [eventually_ge_atTop 1, h3, hb.eventually_ge_atTop 1] with n h1 h2 h3
  have hn : (0:ℝ) < n := by exact_mod_cast h1
  set b := bestCount f' n
  have hl : 0 ≤ log (3 * b) := log_nonneg (by linarith)
  rw [id, Real.norm_of_nonneg hl, Real.norm_of_nonneg (by positivity)] at h2
  have h4 : 3 * (q ^ 2 + 1) / (ε ^ 2 * Q) * log (3 * b) ≤ b := by
    calc _ ≤ 3 * (q ^ 2 + 1) / (ε ^ 2 * Q) *
          (1 / (3 * (3 * (q ^ 2 + 1) / (ε ^ 2 * Q))) * (3 * b)) := by gcongr
      _ = b := by field_simp
  have h5 : 3 * (q ^ 2 + 1) * log (3 * b) ≤ ε ^ 2 * Q * b := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at h4; linarith
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  have hV : vol f f' n / 3 = 2 * Q * (b / n ^ 2) / 3 := rfl
  rw [mul_pow, mul_pow, gLevel, sq_sqrt (by positivity), sq_sqrt (by rw [hV]; positivity), hV]
  calc _ = 2 * (q ^ 2 * log (3 * b)) / (n:ℝ) ^ 2 := by ring
    _ ≤ 2 * (ε ^ 2 * Q * b / 3) / (n:ℝ) ^ 2 := by gcongr; nlinarith
    _ = _ := by ring

end OracleCount.RegularSecond.Formula
