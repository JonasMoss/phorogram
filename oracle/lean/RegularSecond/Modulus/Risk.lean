module

public import RegularSecond.Modulus.Domains
public import RegularSecond.LineFormula.Risk
public import RegularSecond.Select.Risk
public import RegularSecond.Select.Scales

/-! # Uniform approximation of the risk on a fixed relative window -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Modulus

open LineFormula
variable {α A b h a C : ℝ} {n m : ℕ} {Ω : Set ℝ} {f v : ℝ → ℝ}

private theorem approx (hα : 0 < α) (hu : α ≤ 1/2) (hA : 0 < A) (hn : 0 < n)
    (hb : 2 ≤ b) (hcube : b ^ 3 = A * n / 6) (hh : 0 < h)
    (hw : |1/h - b| ≤ b/2) (hf : MemLp f 2 volume)
    (he : risk f n h a = bias f h a + 1 / h / n - ((∫ x, f x ^ 2) - bias f h a) / n)
    (hC : 0 < C) (hp : h ≤ 1 → |bias f h a - h ^ 2 / 12 * A| ≤ C * (h^2 * h^α)) :
    |risk f n h a - smooth b n (1/h)| ≤
      (C * (24 * 2 ^ α / A) + (∫ x, f x ^ 2)) * (b ^ (1-α) / n) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hb₀ : 0 < b := by linarith
  have h₂ : h ≤ 2 / b := by
    rw [le_div_iff₀ hb₀]
    have h₁ : b / 2 ≤ 1 / h := by linarith [(abs_le.mp hw).1]
    rw [le_div_iff₀ hh] at h₁
    linarith
  have h₁ := h₂.trans ((div_le_one hb₀).mpr hb)
  have hr : h^2 * h^α ≤ 24 * 2 ^ α / A * (b^(1-α) / n) := by
    calc
      _ ≤ (2/b)^2 * (2/b)^α := by gcongr
      _ = 4 * 2^α * b / (b ^ 3 * b^α) := by rw [div_rpow (by norm_num) hb₀.le]; field_simp; norm_num
      _ = _ := by
        rw [hcube, rpow_sub hb₀, rpow_one]
        field_simp
        ring
  have hx : h ^ 2 / 12 * A = b ^ 3 / (2 * (1/h)^2 * n) := by
    rw [hcube]; field_simp; norm_num
  have e : risk f n h a - smooth b n (1/h) =
      (bias f h a - h ^ 2 / 12 * A) - ((∫ x, f x ^ 2) - bias f h a) / n := by
    rw [hx,he,smooth]; ring
  have hq : 0 ≤ (∫ x, f x ^ 2) := integral_nonneg fun _ => sq_nonneg _
  have hbias := bias_le_sq' (a := a) hh hf
  have hq' : (∫ x, f x ^ 2) - bias f h a ≤ (∫ x, f x ^ 2) * b^(1-α) :=
    (sub_le_self _ (bias_nonneg _ _ _)).trans
      (le_mul_of_one_le_right hq (one_le_rpow (by linarith) (by linarith)))
  rw [e, add_mul]
  refine (abs_sub _ _).trans (add_le_add ((hp h₁).trans ?_) ?_)
  · rw [mul_assoc]; gcongr
  · rw [abs_of_nonneg (div_nonneg (sub_nonneg.mpr hbias) hn'.le), ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hq' hn'.le

/-- The approximation error is O(m₀^(1−α)/n) without any moment assumption. -/
theorem approx_line (hΩ : Ω ∈ lineDomains) (hf : LineH1 Ω f v)
    (hα : 0 < α) (hu : α ≤ 1/2) (hs : Shift Ω v α) :
    ∃ W > (0:ℝ), ∀ n : ℕ, 0 < n → 2 ≤ lineCount v n → ∀ h a, Fits Ω h a →
      |1 / h - lineCount v n| ≤ lineCount v n / 2 →
      |risk f n h a - smooth (lineCount v n) n (1/h)| ≤ W * (lineCount v n ^ (1-α) / n) := by
  obtain ⟨C,hC,h⟩ := bias_line hΩ hf hα hs
  have hA := hf.slope_pos hΩ
  have hQ := hf.sq_pos
  refine ⟨C * (24 * 2 ^ α / (∫ x, v x ^ 2)) + (∫ x, f x ^ 2), by positivity,
    fun n hn hb h' a H hw => ?_⟩
  exact approx hα hu hA hn hb (hf.count_cube hΩ n) H.1 hw hf.sq
    (hf.risk_bias hΩ H.1 hn) hC (h h' a H)

theorem approx_unit (hf : UnitH1 f v) (hα : 0 < α) (hu : α ≤ 1/2)
    (hs : Shift (Icc (0:ℝ) 1) v α) :
    ∃ W > (0:ℝ), ∀ n : ℕ, 0 < n → 2 ≤ bestCount v n → ∀ m : ℕ, 0 < m →
      |(m:ℝ) - bestCount v n| ≤ bestCount v n / 2 →
      |riskAt f n m - smooth (bestCount v n) n m| ≤ W * (bestCount v n ^ (1-α) / n) := by
  obtain ⟨C,hC,h⟩ := bias_unit hf hα hs
  have hA : 0 < slopeEnergy v := hf.nonuniform
  have hQ : 0 ≤ (∫ x, f x ^ 2) := integral_nonneg fun _ => sq_nonneg _
  refine ⟨C * (24 * 2 ^ α / slopeEnergy v) + (∫ x, f x ^ 2), by positivity,
    fun n hn hb m hm hw => ?_⟩
  have e := approx (h := 1 / m) (a := 0) hα hu hA hn hb (bestCount_cube hA n)
    (by positivity) (by simpa using hw) hf.memLp
    (by rw [one_div_one_div]; exact riskAt_eq' hf hm hn) hC (fun _ => h m hm)
  rwa [one_div_one_div] at e

end OracleCount.RegularSecond.Modulus
