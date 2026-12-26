module

public import RegularSecond.LineFormula.Domain

/-! # Section 1: the risk of every allowed grid

With μ = 1/h, $M(h,a)=\mu/n+(1+1/n)E(h,a)-\|f\|^2/n$ and $E=A/(12\mu^2)+o(\mu^{-2})$ uniformly in
the origin. So the risk is close to `smooth` near μ = m₀, and larger elsewhere. -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond

namespace LineFormula

variable {b x : ℝ} {n : ℕ}

/-- The leading risk at μ = x, written with b = m₀: x/n + b³/(2x²n). -/
def smooth (b : ℝ) (n : ℕ) (x : ℝ) : ℝ := x / n + b ^ 3 / (2 * x ^ 2 * n)

theorem smooth_eq (hn : 0 < n) (hx : 0 < x) : smooth b n x =
    3 / 2 * (b / n) + (x - b) ^ 2 * (2 * x + b) / (2 * x ^ 2 * n) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  unfold smooth; field_simp; ring

theorem smooth_near (hn : 0 < n) (hb : 0 < b) (h : |x - b| ≤ b / 2) :
    3 / 2 * (b / n) + (x - b) ^ 2 / (2 * b * n) ≤ smooth b n x ∧
      smooth b n x ≤ 3 / 2 * (b / n) + 4 * (x - b) ^ 2 / (b * n) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  obtain ⟨h1, h2⟩ := abs_le.mp h
  have hx0 : 0 < x := by linarith
  rw [smooth_eq hn hx0]
  constructor <;> refine add_le_add le_rfl ?_
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : x ^ 2 ≤ (2 * x + b) * b := by nlinarith
    calc _ = (x - b) ^ 2 * (2 * n) * x ^ 2 := by ring
      _ ≤ (x - b) ^ 2 * (2 * n) * ((2 * x + b) * b) := by gcongr
      _ = _ := by ring
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : (2 * x + b) * b ≤ 4 * (2 * x ^ 2) := by nlinarith
    calc _ = (x - b) ^ 2 * n * ((2 * x + b) * b) := by ring
      _ ≤ (x - b) ^ 2 * n * (4 * (2 * x ^ 2)) := by gcongr
      _ = _ := by ring

/-- Away from b the leading risk is larger by a multiple of (x+b)/n. -/
theorem smooth_gap (hn : 0 < n) (hb : 0 < b) (hx : 0 < x) {ε : ℝ} (hε : 0 < ε)
    (h : ε * b < |x - b|) :
    3 / 2 * (b / n) + ε ^ 2 / (2 * (1 + ε) ^ 2) * ((x + b) / n) ≤ smooth b n x := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rw [smooth_eq hn hx]
  refine add_le_add le_rfl ?_
  have h9 : ε * x ≤ (1 + ε) * |x - b| := by
    have := abs_nonneg (x - b)
    have := le_abs_self (x - b)
    nlinarith
  have k1 : (ε * x) ^ 2 ≤ (1 + ε) ^ 2 * (x - b) ^ 2 := by
    rw [← sq_abs (x - b), ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) h9 2
  calc _ = (ε * x) ^ 2 / (1 + ε) ^ 2 * (x + b) / (2 * x ^ 2 * n) := by field_simp
    _ ≤ ((1 + ε) ^ 2 * (x - b) ^ 2) / (1 + ε) ^ 2 * (2 * x + b) / (2 * x ^ 2 * n) := by
        gcongr; linarith
    _ = _ := by field_simp

end LineFormula
open LineFormula

variable {f f' : ℝ → ℝ} {Ω : Set ℝ} {h a : ℝ} {n : ℕ} {𝒢 : Set (ℝ × ℝ)}

namespace LineH1
variable (hΩ : Ω ∈ lineDomains) (hf : LineH1 Ω f f')
include hΩ hf

theorem count_cube (n : ℕ) : lineCount f' n ^ 3 = (∫ x, f' x ^ 2) * n / 6 := by
  have := slope_pos hΩ hf
  rw [lineCount, ← rpow_natCast, ← rpow_mul (by positivity)]; norm_num

theorem count_pos (hn : 0 < n) : 0 < lineCount f' n := by
  have := slope_pos hΩ hf
  unfold lineCount; positivity

theorem count_tendsto : Tendsto (lineCount f') atTop atTop := by
  have := slope_pos hΩ hf
  refine (tendsto_rpow_atTop (by norm_num)).comp ?_
  have h1 : (fun n : ℕ => (∫ x, f' x ^ 2) * n / 6) = fun n : ℕ => (∫ x, f' x ^ 2) / 6 * n := by
    ext n; ring
  rw [h1]
  exact tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity)

/-- The risk in terms of the bias. -/
theorem risk_bias (hh : 0 < h) (hn : 0 < n) :
    risk f n h a = bias f h a + 1 / h / n - ((∫ x, f x ^ 2) - bias f h a) / n := by
  rw [risk_eq_weak' (weak hΩ hf) hh hn, bias_add_avg hh hf.sq, one_div, mul_inv, one_div, div_eq_mul_inv (h⁻¹),
    mul_comm (h⁻¹)]

theorem le_risk (hh : 0 < h) (hn : 0 < n) : (1 / h - ∫ x, f x ^ 2) / n ≤ risk f n h a := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have h0 := bias_nonneg f h a
  have h1 : 0 ≤ bias f h a / n := by positivity
  rw [risk_bias hΩ hf hh hn, sub_div, sub_div]; linarith

/-- **(1b)** The risk from 1/h ≥ d m₀ on, up to a small multiple of m₀/n, for all origins. -/
theorem risk_smooth {d ε : ℝ} (hd : 0 < d) (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop, ∀ h a, Fits Ω h a →
    d * lineCount f' n ≤ 1 / h →
      |risk f n h a - smooth (lineCount f' n) n (1 / h)| ≤ ε * (lineCount f' n / n) := by
  have hA := slope_pos hΩ hf
  have hq := sq_pos hf
  obtain ⟨h₀, h0, _, hb⟩ := bias_limit hΩ hf
    (show 0 < ε / 2 * d ^ 2 * (∫ x, f' x ^ 2) / 6 by positivity)
  filter_upwards [(count_tendsto hΩ hf).eventually_ge_atTop (max (1 / h₀ / d)
    (max 1 (2 * (∫ x, f x ^ 2) / ε))), eventually_ge_atTop 1] with n h1 h3 h a H hm
  have hn' : (0:ℝ) < n := by exact_mod_cast h3
  have hcube := count_cube hΩ hf n
  have h4 := (le_max_left _ _).trans h1
  have h5 := (le_max_left _ _).trans ((le_max_right _ _).trans h1)
  have h6 := (le_max_right _ _).trans ((le_max_right _ _).trans h1)
  have hh := H.1
  set b := lineCount f' n
  set A := ∫ x, f' x ^ 2
  set q := ∫ x, f x ^ 2
  have hb0 : 0 < b := by linarith
  rw [div_le_iff₀ hd] at h4
  have h7 : 1 / h₀ ≤ 1 / h := by linarith
  have hh0 : h ≤ h₀ := by rwa [one_div_le_one_div h0 hh] at h7
  have k1 := hb h a H hh0
  have k2 := bias_le_sq' (a := a) hh hf.sq
  have k3 := bias_nonneg f h a
  have e : risk f n h a - smooth b n (1 / h) =
      (bias f h a - A / 12 * h ^ 2) - (q - bias f h a) / n := by
    rw [risk_bias hΩ hf hh h3, smooth, hcube]; field_simp; ring
  rw [e]
  have k4 : (q - bias f h a) / n ≤ ε / 2 * (b / n) := by
    rw [← mul_div_assoc]
    gcongr
    rw [div_le_iff₀ hε] at h6; linarith
  have k5 : 0 ≤ (q - bias f h a) / n := div_nonneg (by linarith) hn'.le
  have k7 : h ≤ 1 / (d * b) := by rwa [le_one_div hh (by positivity)]
  have k6 : ε / 2 * d ^ 2 * A / 6 * h ^ 2 ≤ ε / 2 * (b / n) := by
    calc _ ≤ ε / 2 * d ^ 2 * A / 6 * (1 / (d * b)) ^ 2 := by gcongr
      _ = ε / 2 * (b * (A * n / 6) / (b ^ 3 * n)) := by field_simp
      _ = ε / 2 * (b / n) := by rw [← hcube]; field_simp
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg k5]; linarith

variable (h𝒢 : 𝒢 ∈ lineFamilies Ω)

include h𝒢 in
/-- The least risk is at most the least value of the leading risk, up to a small multiple. -/
theorem best_upper {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop,
    bestRisk 𝒢 f n ≤ 3 / 2 * (lineCount f' n / n) + ε * (lineCount f' n / n) := by
  filter_upwards [risk_smooth hΩ hf one_pos (half_pos hε), eventually_ge_atTop 1,
    (count_tendsto hΩ hf).eventually_ge_atTop (max 2 (8 / ε))] with n h1 h2 h3
  have hn' : (0:ℝ) < n := by exact_mod_cast h2
  have h4 := (le_max_left _ _).trans h3
  have h5 := (le_max_right _ _).trans h3
  set b := lineCount f' n
  have hb : 0 < b := by linarith
  have m1 : b ≤ ⌈b⌉₊ := Nat.le_ceil b
  have m2 : (⌈b⌉₊:ℝ) ≤ b + 1 := (Nat.ceil_lt_add_one hb.le).le
  have hm := nat_mem h𝒢 (Nat.ceil_pos.mpr hb)
  have h6 := (abs_le.mp (h1 _ _ (fits_of_mem h𝒢 hm) (by rwa [one_mul, one_div_one_div]))).2
  simp only [one_div_one_div] at h6
  have h7 := (smooth_near (x := ⌈b⌉₊) h2 hb (by rw [abs_le]; constructor <;> linarith)).2
  have h8 : 4 * ((⌈b⌉₊:ℝ) - b) ^ 2 / (b * n) ≤ ε / 2 * (b / n) := by
    have k : ((⌈b⌉₊:ℝ) - b) ^ 2 ≤ 1 := by nlinarith
    rw [div_le_iff₀ hε] at h5
    calc _ ≤ 4 * 1 / (1 * (n:ℝ)) := by gcongr; linarith
      _ = 4 / n := by ring
      _ ≤ (ε / 2 * b) / n := by gcongr; linarith
      _ = _ := by ring
  have h9 := bestRisk_le f n hm
  simp only at h9
  linarith

/-- **(4)** Far from m₀ the risk is large, uniformly in the origin. -/
theorem bias_gap {ε : ℝ} (hε : 0 < ε) : ∃ c > (0:ℝ), ∀ᶠ n : ℕ in atTop, ∀ h a, Fits Ω h a →
    ε * lineCount f' n < |1 / h - lineCount f' n| →
      3 / 2 * (lineCount f' n / n) + c * ((1 / h + lineCount f' n) / n) ≤ risk f n h a := by
  obtain ⟨c₀, hc₀, hb⟩ := bias_lower hΩ hf
  have hA := slope_pos hΩ hf
  have hq := sq_pos hf
  set A := ∫ x, f' x ^ 2 with hAd
  set q := ∫ x, f x ^ 2
  set d := min 1 √(6 * c₀ / (5 * A))
  have hd : 0 < d := by positivity
  have hd2 : d ^ 2 ≤ 6 * c₀ / (5 * A) := by
    calc _ ≤ √(6 * c₀ / (5 * A)) ^ 2 := by gcongr; exact min_le_right _ _
      _ = _ := Real.sq_sqrt (by positivity)
  set κ := ε ^ 2 / (2 * (1 + ε) ^ 2)
  have hκ : 0 < κ := by positivity
  have hκ1 : κ ≤ 1 / 2 := by
    simp only [κ]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  refine ⟨κ / 2, by positivity, ?_⟩
  filter_upwards [risk_smooth hΩ hf hd (show 0 < κ / 4 by positivity), eventually_ge_atTop 1,
    (count_tendsto hΩ hf).eventually_ge_atTop (max (1 / d) (max 1 q))] with n h1 h3 h4 h a H hfar
  have hn' : (0:ℝ) < n := by exact_mod_cast h3
  have hcube := count_cube hΩ hf n
  have hh := H.1
  rw [← hAd] at hcube
  have hM0 := (le_max_left _ _).trans h4
  have hM1 := (le_max_left _ _).trans ((le_max_right _ _).trans h4)
  have hM2 := (le_max_right _ _).trans ((le_max_right _ _).trans h4)
  set b := lineCount f' n
  have hb0 : 0 < b := by linarith
  have hbn : 0 < b / n := by positivity
  set x := 1 / h with hx
  have hx0 : 0 < x := by positivity
  have h11 : b / n ≤ (x + b) / n := by gcongr; linarith
  rcases le_or_gt (d * b) x with h5 | h5
  · have h6 := (abs_le.mp (h1 h a H h5)).1
    have h10 := smooth_gap h3 hb0 hx0 hε hfar
    change _ + κ * _ ≤ _ at h10
    nlinarith
  · have h6 := hb h a H
    have h7 : bias f h a - q / n ≤ risk f n h a := by
      rw [risk_bias hΩ hf hh h3]
      have k1 : 0 ≤ 1 / h / n := by positivity
      have k2 : (q - bias f h a) / n ≤ q / n := by
        gcongr; linarith [bias_nonneg f h a]
      linarith
    have hdb : 1 ≤ d * b := by rwa [div_le_iff₀ hd, mul_comm] at hM0
    have h12 : 1 / (d * b) ≤ min h 1 := by
      refine le_min ?_ ?_
      · rw [one_div_le (by positivity) hh]; exact h5.le
      · rw [div_le_one (by positivity)]; exact hdb
    have h8 : 5 * (b / n) ≤ c₀ * min h 1 ^ 2 := by
      calc _ = c₀ / (6 * c₀ / (5 * A) * b ^ 2) := by
            have hn2 : (n:ℝ) = 6 * b ^ 3 / A := by rw [hcube]; field_simp
            rw [hn2]; field_simp
        _ ≤ c₀ / (d ^ 2 * b ^ 2) := by gcongr
        _ = c₀ * (1 / (d * b)) ^ 2 := by field_simp
        _ ≤ _ := by gcongr
    have h9 : q / n ≤ b / n := by gcongr
    have h10 : (x + b) / n ≤ 2 * (b / n) := by
      rw [← mul_div_assoc]; gcongr
      have : d * b ≤ 1 * b := by gcongr; exact min_le_left _ _
      linarith
    nlinarith

include h𝒢 in
/-- The same against the least risk. -/
theorem risk_gap {ε : ℝ} (hε : 0 < ε) : ∃ c > (0:ℝ), ∀ᶠ n : ℕ in atTop, ∀ h a, Fits Ω h a →
    ε * lineCount f' n < |1 / h - lineCount f' n| →
      bestRisk 𝒢 f n + c * ((1 / h + lineCount f' n) / n) ≤ risk f n h a := by
  obtain ⟨c, hc, H⟩ := bias_gap hΩ hf hε
  refine ⟨c / 2, by positivity, ?_⟩
  filter_upwards [H, best_upper hΩ hf h𝒢 (half_pos hc), eventually_ge_atTop 1] with n h1 h2 h3 h a hG hfar
  have hn' : (0:ℝ) < n := by exact_mod_cast h3
  have h4 := h1 h a hG hfar
  have : 0 < 1 / h := by have := hG.1; positivity
  have h5 : lineCount f' n / n ≤ (1 / h + lineCount f' n) / n := by gcongr; linarith
  nlinarith

include h𝒢 in
theorem best_two : ∀ᶠ n : ℕ in atTop, bestRisk 𝒢 f n ≤ 2 * (lineCount f' n / n) := by
  filter_upwards [best_upper hΩ hf h𝒢 (show (0:ℝ) < 1 / 2 by norm_num)] with n h
  linarith

end LineH1
end OracleCount.RegularSecond
