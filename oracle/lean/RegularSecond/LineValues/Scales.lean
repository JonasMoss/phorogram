module

public import RegularSecond.LineValues.Density
public import RegularSecond.LineValues.Slow

/-! # Scales and risk at a stage, for the final density -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.LineValues
open LineFormula

variable {f f' F : ℝ → ℝ} {Ω : Set ℝ} {n N : ℕ}

/-- m₀ and γ_n at a stage. -/
theorem stage_scales (hΩ : Ω ∈ lineDomains) (hf : LineH1 Ω f f') (hN : 10 ≤ N) (hn : 0 < n)
    (hs : |(∫ x, f' x ^ 2) * n / (6 * N ^ 3) - 1| ≤ 1 / 100) :
    |lineCount f' n - N| ≤ N / 100 ∧
    (∫ x, f' x ^ 2) * √(∫ x, f x ^ 2) / 24 * scale N ≤ lineScale f f' n ∧
    lineScale f f' n ≤ (∫ x, f' x ^ 2) * √(∫ x, f x ^ 2) * scale N ∧
    3 * (N:ℝ) ^ 3 / (∫ x, f' x ^ 2) ≤ n ∧ log (N:ℝ) / 2 ≤ log (lineCount f' n) ∧
    log (lineCount f' n) ≤ log N + 1 := by
  have hA := hf.slope_pos hΩ
  have hc := hf.count_cube hΩ n
  have hN' : (10:ℝ) ≤ N := by exact_mod_cast hN
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  obtain ⟨s1, s2⟩ := abs_le.mp hs
  have hb0 := hf.count_pos hΩ hn
  have hQ : 0 < √(∫ x, f x ^ 2) := sqrt_pos.mpr hf.sq_pos
  rw [lineScale]
  set A := ∫ x, f' x ^ 2
  set Q := √(∫ x, f x ^ 2)
  set b := lineCount f' n
  have hAn1 : A * n ≤ 101 / 100 * (6 * N ^ 3) := by
    rw [← div_le_iff₀ (by positivity)]; linarith
  have hAn2 : 99 / 100 * (6 * N ^ 3) ≤ A * n := by
    rw [← le_div_iff₀ (by positivity)]; linarith
  have b1 : b ≤ 101 / 100 * N := by
    refine le_of_pow_le_pow_left₀ three_ne_zero (by positivity) ?_
    rw [hc, mul_pow]; nlinarith [pow_pos (by linarith : (0:ℝ) < N) 3]
  have b2 : 99 / 100 * N ≤ b := by
    refine le_of_pow_le_pow_left₀ three_ne_zero hb0.le ?_
    rw [hc, mul_pow]; nlinarith [pow_pos (by linarith : (0:ℝ) < N) 3]
  have l0 : 1 ≤ log (N:ℝ) := by
    rw [le_log_iff_exp_le (by linarith)]; linarith [exp_one_lt_d9]
  have l1 : log (N:ℝ) / 2 ≤ log b := by
    have k := log_le_log (by positivity) b2
    rw [log_mul (by norm_num) (by positivity)] at k
    have := one_sub_inv_le_log_of_pos (show (0:ℝ) < 99 / 100 by norm_num)
    norm_num at this
    linarith
  have l2 : log b ≤ log N + 1 := by
    have k := log_le_log hb0 b1
    rw [log_mul (by norm_num) (by positivity)] at k
    have := log_le_sub_one_of_pos (show (0:ℝ) < 101 / 100 by norm_num)
    linarith
  have r1 : √(N * log N) / 2 ≤ √(b * log b) := by
    apply le_sqrt_of_sq_le
    rw [div_pow, sq_sqrt (by positivity)]
    calc _ = (N / 2 : ℝ) * (log N / 2) := by ring
      _ ≤ _ := mul_le_mul (by linarith) l1 (by linarith) hb0.le
  have r2 : √(b * log b) ≤ 2 * √(N * log N) := by
    refine sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [mul_pow, sq_sqrt (by positivity)]
    calc _ ≤ (2 * N : ℝ) * (2 * log N) :=
          mul_le_mul (by linarith) (by linarith) (by linarith) (by positivity)
      _ = _ := by ring
  have n1 : (n:ℝ) ≤ 12 * N ^ 3 / A := by
    rw [le_div_iff₀ hA]; nlinarith [pow_pos (by linarith : (0:ℝ) < N) 3]
  have n2 : 3 * (N:ℝ) ^ 3 / A ≤ n := by
    rw [div_le_iff₀ hA]; nlinarith [pow_pos (by linarith : (0:ℝ) < N) 3]
  refine ⟨by rw [abs_le]; constructor <;> linarith, ?_, ?_, n2, l1, l2⟩
  · calc _ = Q * (√(N * log N) / 2) / (12 * N ^ 3 / A) := by rw [scale]; field_simp; norm_num
      _ ≤ _ := by gcongr
  · calc _ ≤ Q * (2 * √(N * log N)) / (3 * N ^ 3 / A) := by gcongr
      _ = 2 / 3 * (A * Q * scale N) := by rw [scale]; field_simp
      _ ≤ _ := by
        have : 0 ≤ A * Q * scale N := mul_nonneg (by positivity) (scale_nonneg N)
        linarith

/-- What holds at a stage. -/
structure At (Ω : Set ℝ) (f f' F : ℝ → ℝ) (ε : ℝ) (N n : ℕ) : Prop where
  ten : 10 ≤ N
  large : 1 / ε ≤ N
  pos : 0 < n
  near : |lineCount f' n - N| ≤ N / 100
  lower : (∫ x, f' x ^ 2) * √(∫ x, f x ^ 2) / 24 * scale N ≤ lineScale f f' n
  upper : lineScale f f' n ≤ (∫ x, f' x ^ 2) * √(∫ x, f x ^ 2) * scale N
  log_lower : log (N:ℝ) / 2 ≤ log (lineCount f' n)
  log_upper : log (lineCount f' n) ≤ log N + 1
  risk : ∀ h a, Fits Ω h a → |risk f n h a + (∫ x, f x ^ 2) / n - rough F n h a| ≤ ε * scale N

/-- Stages exist beyond every n₀. -/
theorem Swings.pick {P : (ℝ → ℝ → ℝ) → ℝ → ℕ → Prop} (S : Swings F f' P) (hΩ : Ω ∈ lineDomains)
    (hf : LineH1 Ω f f') (hF : ∀ h a, Fits Ω h a → bias f h a = bias F h a) {ε : ℝ} (hε : 0 < ε)
    {q : ℕ → Prop} (hq : ∀ᶠ n in atTop, q n) : ∃ N n : ℕ, q n ∧ At Ω f f' F ε N n ∧
      ∃ δ, 0 < δ ∧ δ ≤ ε ∧ P (rough F n) δ N := by
  have hA := hf.slope_pos hΩ
  have hQ := hf.sq_pos
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp hq
  set A := ∫ x, f' x ^ 2 with hAd
  set Q := ∫ x, f x ^ 2 with hQd
  set ε' := min ε (min (1 / 100) (min (1 / (A * n₀ + 1)) (1 / ((Q * A / ε) ^ 2 + 1))))
  have h0 : 0 < ε' := by positivity
  have h1 : ε' ≤ ε := min_le_left _ _
  have h2 : ε' ≤ 1 / 100 := (min_le_right _ _).trans (min_le_left _ _)
  have h3 : ε' ≤ 1 / (A * n₀ + 1) :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  have h4 : ε' ≤ 1 / ((Q * A / ε) ^ 2 + 1) :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
  obtain ⟨N, n, a1, a2, a3, δ, a4, a5, a6⟩ := S ε' h0
  have big {x : ℝ} (hx : 0 < x) (h : ε' ≤ 1 / x) : x ≤ N := by
    refine le_trans ?_ a1
    rw [le_div_iff₀ h0]
    rw [le_div_iff₀ hx] at h; linarith
  have b1 : 100 ≤ (N:ℝ) := big (by norm_num) h2
  have b2 : A * n₀ + 1 ≤ N := big (by positivity) h3
  have b3 : (Q * A / ε) ^ 2 + 1 ≤ N := big (by positivity) h4
  have hN : 10 ≤ N := by exact_mod_cast (by linarith : (10:ℝ) ≤ N)
  have hn' : (0:ℝ) < n := by exact_mod_cast a2
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := stage_scales hΩ hf hN a2 (a3.trans h2)
  refine ⟨N, n, hn₀ n ?_, ⟨hN, (one_div_le_one_div_of_le h0 h1).trans a1, a2, c1, c2, c3, c5, c6,
    fun h a H => ?_⟩, δ, a4, a5.trans h1, a6⟩
  · have : (n₀:ℝ) ≤ n := by
      refine le_trans ?_ c4
      rw [le_div_iff₀ hA]
      have : (N:ℝ) ≤ N ^ 3 := le_self_pow₀ (by linarith) three_ne_zero
      linarith
    exact_mod_cast this
  · have hh := H.1
    have k1 := bias_le_sq' (a := a) hh hf.sq
    have k2 := bias_nonneg f h a
    rw [hf.risk_bias hΩ hh a2, rough, ← hF h a H, ← hQd]
    have e : bias f h a + 1 / h / n - (Q - bias f h a) / n + Q / n - (1 / (n * h) + bias f h a) =
        bias f h a / n := by field_simp; ring
    rw [e, abs_of_nonneg (by positivity)]
    calc _ ≤ Q / (3 * N ^ 3 / A) := by gcongr
      _ = Q * A / N ^ 3 / 3 := by field_simp
      _ ≤ Q * A / N ^ 3 := div_le_self (by positivity) (by norm_num)
      _ ≤ _ := err_small hε (by omega) (by linarith)

/-- The level sets up to 2γ_n are near N. -/
theorem At.win {ε h : ℝ} (S : At Ω f f' F ε N n) (hh : 0 < h)
    (h2 : |1 / h - lineCount f' n| ≤ 1 / 20 * lineCount f' n) : Win N h := by
  have hN' : (10:ℝ) ≤ N := by exact_mod_cast S.ten
  obtain ⟨a1, a2⟩ := abs_le.mp S.near
  obtain ⟨a3, a4⟩ := abs_le.mp h2
  refine ⟨hh, ?_⟩
  have : |1 / h - N| ≤ N / 10 := by rw [abs_le]; constructor <;> linarith
  linarith

end OracleCount.RegularSecond.LineValues
