module

public import RegularSecond.LineFormula.Transfer
public import RegularSecond.LineSpline.Light
public import RegularSecond.LineSpline.Interface

/-! # The noise over few integers

`NoiseUpperLine`: the Gaussian bound for a list of grids, transferred to the sample. Bins that expect
at least $m_0^{5/4}$ observations go through the strong approximation, the others through the
one-sided tail, which is why no condition on the tails of f is needed. -/

open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology BigOperators
open OracleCount.RegularSecond.Formula (lev lev_nonneg)
open OracleCount.RegularSecond.LineFormula
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.LineSpline

variable {Ω : Set ℝ} {f f' : ℝ → ℝ}

/-- The numbers needed for one n. b is m₀, γ the scale, D the error of the coupling. -/
structure Sizes (ε K₁ R b γ D : ℝ) (n : ℕ) : Prop where
  pos : 0 < n
  two : 2 ≤ b
  scale : 0 < γ
  num : 2 * b ≤ n
  /-- the change of the statistic -/
  heavy : 2 * √b / n + (√b + 1) * (4 * D ^ 2) * (2 * b / n / b ^ (5 / 4 : ℝ)) ≤ ε / 4 * γ
  /-- the light bins -/
  mean : (1 + R) * (√b / n) ≤ ε / 8 * γ
  tail : 2 * b * (K₁ * √n * exp (-((ε / 8 * γ * (n ^ 2 / (2 * b))) ^ 2 /
    (2 * (6 * b ^ (5 / 4 : ℝ) * n + 2 * n))))) ≤ 1 / n

theorem sizes (hΩ : Ω ∈ lineDomains) (hf : LineH1 Ω f f') {ε K₁ C : ℝ} (hε : 0 < ε) (hK : 1 ≤ K₁) : ∀ᶠ n : ℕ in atTop,
      Sizes ε K₁ (∫ x, f x ^ 2) (lineCount f' n) (lineScale f f' n) (C * log n) n := by
  have hR := hf.sq_pos
  have hA := hf.slope_pos hΩ
  set R := ∫ x, f x ^ 2 with hRd
  set A := ∫ x, f' x ^ 2 with hAd
  set a := (A / 6) ^ (1 / 3 : ℝ) with had
  have ha : 0 < a := by positivity
  set c₀ := 6 * ε ^ 2 * R / (4096 * A) * a ^ (3 / 4 : ℝ) with hc₀
  have hc0 : 0 < c₀ := by positivity
  filter_upwards [hf.scale_facts hΩ (max 2 ((8 * (3 + 1 + R) / (ε * √R)) ^ 2 + 1)),
    (exp_small_pow hc0 (show (0:ℝ) < 1 / 4 by norm_num) K₁ (7/2)).eventually_le_const one_pos,
    eventually_log_le 2 (show (0:ℝ) < 1 / 12 by norm_num)
      (show 0 < a ^ (1 / 4 : ℝ) / (16 * C ^ 2 + 1) by positivity),
    Spline.ord_small (2 * a) (a := 1 / 3) (b := 1) (ε := 1) (by norm_num) one_pos]
    with n ⟨hn, hb1, hb2, hlb, hγ⟩ h1 h2 h3
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have eb : lineCount f' n = a * (n:ℝ) ^ (1 / 3 : ℝ) := by
    rw [lineCount, had, ← mul_rpow (by positivity) hn'.le]; congr 1; ring
  have eb3 : lineCount f' n ^ 3 = A * n / 6 := hf.count_cube hΩ n
  have eγ : lineScale f f' n = √R * √(log (lineCount f' n)) * (√(lineCount f' n) / n) := by
    rw [lineScale, sqrt_mul (by linarith)]; ring
  have hnum := h3 (2 * a * (n:ℝ) ^ (1 / 3 : ℝ)) ⟨by positivity, le_rfl⟩
  rw [mul_assoc, ← eb, rpow_one, one_mul] at hnum
  set b := lineCount f' n
  set γ := lineScale f f' n
  have hb0 : 0 < b := by linarith
  have hb : 2 ≤ b := (le_max_left _ _).trans hb2
  have hl1 := (le_max_right _ _).trans hlb
  have hsR : 0 < √R := sqrt_pos.mpr hR
  have hl2 : 8 * (3 + 1 + R) / (ε * √R) ≤ √(log b) := le_sqrt_of_sq_le (by linarith)
  have hl3 : 1 ≤ √(log b) := by
    refine le_sqrt_of_sq_le ?_
    have : 0 ≤ (8 * (3 + 1 + R) / (ε * √R)) ^ 2 := by positivity
    linarith
  rw [div_le_iff₀ (by positivity)] at hl2
  set s := √b / n with hs
  have hs0 : 0 ≤ s := by positivity
  have hsγ : (3 + 1 + R) * s ≤ ε / 8 * γ := by
    rw [eγ]
    have := mul_le_mul_of_nonneg_right hl2 hs0
    calc (3 + 1 + R) * s = 8 * (3 + 1 + R) * s / 8 := by ring
      _ ≤ √(log b) * (ε * √R) * s / 8 := by gcongr
      _ = _ := by ring
  have hγ1 : √R * s ≤ γ := by
    rw [eγ]
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hsR.le hl3) hs0
  have hRs : 0 ≤ R * s := by positivity
  have hsb : 1 ≤ √b := by rw [show (1:ℝ) = √1 by simp]; exact sqrt_le_sqrt (by linarith)
  refine ⟨hn, hb, hγ, hnum, ?_, by linarith, ?_⟩
  · have p1 : b ^ (5 / 4 : ℝ) = b * b ^ (1 / 4 : ℝ) := by
      rw [← rpow_one_add' hb0.le (by norm_num)]; norm_num
    have q0 : 0 < b ^ (1 / 4 : ℝ) := by positivity
    have p2 : 16 * (C * log n) ^ 2 ≤ b ^ (1 / 4 : ℝ) := by
      have e1 : b ^ (1 / 4 : ℝ) = a ^ (1 / 4 : ℝ) * (n:ℝ) ^ (1 / 12 : ℝ) := by
        rw [eb, mul_rpow ha.le (by positivity), ← rpow_mul hn'.le]; norm_num
      rw [rpow_two] at h2
      rw [e1]
      calc 16 * (C * log n) ^ 2 = 16 * C ^ 2 * log n ^ 2 := by ring
        _ ≤ (16 * C ^ 2 + 1) * (a ^ (1 / 4 : ℝ) / (16 * C ^ 2 + 1) * (n:ℝ) ^ (1 / 12 : ℝ)) := by
            gcongr; linarith
        _ = _ := by field_simp
    have p3 : (√b + 1) * (4 * (C * log n) ^ 2) * (2 * b / n / b ^ (5 / 4 : ℝ)) ≤ s := by
      rw [p1]
      calc _ ≤ (2 * √b) * (4 * (C * log n) ^ 2) * (2 * b / n / (b * b ^ (1 / 4 : ℝ))) := by
            gcongr; linarith
        _ = 16 * (C * log n) ^ 2 / b ^ (1 / 4 : ℝ) * s := by rw [hs]; field_simp; ring
        _ ≤ 1 * s := by gcongr; rwa [div_le_one q0]
        _ = s := one_mul s
    have p4 : 2 * √b / n = 2 * s := by rw [hs]; ring
    rw [p4]
    have : 0 ≤ ε / 8 * γ := by positivity
    linarith
  · set l := b ^ (5 / 4 : ℝ) with hl
    have hl0 : 1 ≤ l := one_le_rpow (by linarith) (by norm_num)
    have k1 : c₀ * (n:ℝ) ^ (1 / 4 : ℝ) ≤ (ε / 8 * γ * (n ^ 2 / (2 * b))) ^ 2 / (2 * (6 * l * n + 2 * n)) := by
      have e1 : a ^ (3 / 4 : ℝ) * (n:ℝ) ^ (1 / 4 : ℝ) = b ^ (3 / 4 : ℝ) := by
        rw [eb, mul_rpow ha.le (by positivity), ← rpow_mul hn'.le]; norm_num
      have e2 : l * b * b ^ (3 / 4 : ℝ) = b ^ 3 := by
        rw [hl, mul_right_comm, ← rpow_add hb0, ← rpow_add_one hb0.ne', ← rpow_natCast]; norm_num
      have e3 : (n:ℝ) = 6 * (l * b * b ^ (3 / 4 : ℝ)) / A := by rw [e2, eb3]; field_simp
      have k2 : ε / 8 * (√R * s) * (n ^ 2 / (2 * b)) ≤ ε / 8 * γ * (n ^ 2 / (2 * b)) := by gcongr
      have k3 : (ε / 8 * (√R * s) * (n ^ 2 / (2 * b))) ^ 2 = ε ^ 2 * R * n ^ 2 / (256 * b) := by
        have : (ε / 8 * (√R * s) * (n ^ 2 / (2 * b))) ^ 2 =
            ε ^ 2 / 64 * (√R ^ 2 * √b ^ 2) * n ^ 2 / (4 * b ^ 2) := by rw [hs]; field_simp; ring
        rw [this, sq_sqrt hR.le, sq_sqrt hb0.le]; field_simp; ring
      rw [le_div_iff₀ (by positivity)]
      calc _ ≤ c₀ * (n:ℝ) ^ (1 / 4 : ℝ) * (16 * l * n) :=
            mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
        _ = 6 * ε ^ 2 * R / (4096 * A) * b ^ (3 / 4 : ℝ) * (16 * l * n) := by rw [hc₀, ← e1]; ring
        _ = ε ^ 2 * R * n * (6 * (l * b * b ^ (3 / 4 : ℝ)) / A) / (256 * b) := by field_simp; ring
        _ = ε ^ 2 * R * n ^ 2 / (256 * b) := by rw [← e3]; ring
        _ ≤ _ := by rw [← k3]; exact pow_le_pow_left₀ (by positivity) k2 2
    rw [le_div_iff₀ hn']
    refine le_trans ?_ h1
    calc _ ≤ (n:ℝ) ^ 2 * (K₁ * √n * exp (-(c₀ * (n:ℝ) ^ (1 / 4 : ℝ)))) * n := by
          gcongr; nlinarith
      _ = K₁ * (((n:ℝ) ^ (3:ℝ) * (n:ℝ) ^ (1 / 2 : ℝ)) * exp (-(c₀ * (n:ℝ) ^ (1 / 4 : ℝ)))) := by
        rw [sqrt_eq_rpow, show (3:ℝ) = ↑(3:ℕ) by norm_num, rpow_natCast]; ring
      _ = _ := by rw [← rpow_add hn']; norm_num

end OracleCount.RegularSecond.LineSpline
