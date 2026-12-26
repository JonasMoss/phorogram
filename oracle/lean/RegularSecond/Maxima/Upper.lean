module

public import RegularSecond.Maxima.Diag
public import RegularSecond.Maxima.Tail

/-! # The upper half of Lemma 1 -/

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond
open Maxima

theorem gLevel_nonneg (N : ℝ) : 0 ≤ gLevel N := sqrt_nonneg _

theorem gLevel_sq {N : ℝ} (hN : 1 ≤ N) : gLevel N ^ 2 = 2 * log N :=
  sq_sqrt (mul_nonneg zero_le_two (log_nonneg hN))

/-- $N=e^{L^2/2}$. -/
theorem eq_exp_gLevel {N : ℝ} (hN : 1 ≤ N) : N = exp (gLevel N ^ 2 / 2) := by
  rw [gLevel_sq hN, mul_div_cancel_left₀ _ two_ne_zero, exp_log (by linarith)]

theorem measurable_gForm {κ : Type*} [Fintype κ] (A : Matrix κ κ ℝ) (b : κ → ℝ) :
    Measurable (gForm A b) := by
  have : Continuous (gForm A b) := by unfold gForm; fun_prop
  exact this.measurable

/-- The upper half with $\delta=\epsilon/66$. -/
theorem maxima_upper {ε : ℝ} (hε : ε ∈ Ioo (0:ℝ) 1) {κ ι : Type*} [Fintype κ] [Fintype ι]
    (A : ι → Matrix κ κ ℝ) (b : ι → κ → ℝ) {N σ q : ℝ} (hN : 1 ≤ N)
    (hc : (Fintype.card ι : ℝ) ≤ N) (hσ : 0 < σ) (hs : ∀ i, (A i).IsSymm)
    (hq : ∀ i, OpBound (A i) q) (hL : q * gLevel N ≤ ε / 66 * σ)
    (hv : ∀ i, gVar (A i) (b i) ≤ (1 + ε / 66) * σ ^ 2) {z : ℝ} (hz : 0 ≤ z) :
    (normalLaw κ).real {w | ∃ i, σ * ((1 + ε) * gLevel N + z) ≤ gForm (A i) (b i) w} ≤
      N ^ (-ε) * exp (-(z * gLevel N)) := by
  obtain ⟨h0, h1⟩ := hε
  set L := gLevel N with hLd
  have hL0 : 0 ≤ L := gLevel_nonneg N
  set θ := (1 + ε) * L / σ with hθ
  have hθ0 : 0 ≤ θ := by positivity
  have hθσ : θ * σ = (1 + ε) * L := by rw [hθ]; field_simp
  have hθq : θ * q ≤ ε / 33 := by
    have : θ * q = (1 + ε) * (q * L) / σ := by rw [hθ]; ring
    rw [this, div_le_iff₀ hσ]
    nlinarith [mul_pos h0 hσ]
  have hone (i : ι) : (normalLaw κ).real {w | σ * ((1 + ε) * L + z) ≤ gForm (A i) (b i) w} ≤
      exp (-((1 + ε) * (L ^ 2 / 2)) - z * L) := by
    have hθq' : θ * q ≤ 1/8 := by linarith
    refine (upper_tail hθ0 (mgf_form_integrable (hs i) (hq i) (b i) hθ0 hθq')
      (mgf_form (hs i) (hq i) (b i) hθ0 hθq').2).trans (exp_le_exp.2 ?_)
    have hq0 : 0 ≤ θ * q := mul_nonneg hθ0 (hq i).1
    have a1 : θ ^ 2 / 2 * gVar (A i) (b i) * (1 + 8 * (θ * q)) ≤
        θ ^ 2 / 2 * ((1 + ε / 66) * σ ^ 2) * (1 + 8 * (ε / 33)) := by
      refine mul_le_mul (mul_le_mul_of_nonneg_left (hv i) (by positivity)) (by linarith)
        (by linarith) (by positivity)
    have a2 : θ ^ 2 / 2 * ((1 + ε / 66) * σ ^ 2) * (1 + 8 * (ε / 33)) =
        ((1 + ε) * L) ^ 2 / 2 * ((1 + ε / 66) * (1 + 8 * (ε / 33))) := by rw [← hθσ]; ring
    have a3 : (1 + ε / 66) * (1 + 8 * (ε / 33)) ≤ 1 + ε / 2 := by nlinarith
    have a4 := mul_le_mul_of_nonneg_left a3 (show 0 ≤ ((1 + ε) * L) ^ 2 / 2 by positivity)
    have a5 : θ * (σ * ((1 + ε) * L + z)) = ((1 + ε) * L) ^ 2 + (1 + ε) * L * z := by
      rw [← mul_assoc, hθσ]; ring
    have a6 : (1 + ε) * L ^ 2 ≤ ((1 + ε) * L) ^ 2 * (1 - ε / 2) := by
      have : ((1 + ε) * L) ^ 2 * (1 - ε / 2) - (1 + ε) * L ^ 2 =
        (1 + ε) * L ^ 2 * (ε * (1 - ε) / 2) := by ring
      have : 0 ≤ (1 + ε) * L ^ 2 * (ε * (1 - ε) / 2) :=
        mul_nonneg (by positivity) (by nlinarith)
      linarith
    have a7 : 0 ≤ ε * L * z := by positivity
    rw [a5]
    nlinarith
  have hU : {w | ∃ i, σ * ((1 + ε) * L + z) ≤ gForm (A i) (b i) w} =
      ⋃ i, {w | σ * ((1 + ε) * L + z) ≤ gForm (A i) (b i) w} := by ext; simp
  rw [hU]
  refine (measureReal_iUnion_fintype_le _).trans ((Finset.sum_le_sum fun i _ => hone i).trans ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hc (exp_pos _).le).trans (le_of_eq ?_)
  have hl : L ^ 2 / 2 = log N := by rw [hLd, gLevel_sq hN]; ring
  rw [hl, rpow_def_of_pos (by linarith), ← exp_add]
  conv_lhs => rw [← exp_log (show 0 < N by linarith), log_exp, ← exp_add]
  congr 1; ring

theorem maximaUpper : MaximaUpper := fun ε hε => ⟨ε / 66, by linarith [hε.1],
  fun _ _ _ _ A b _ _ _ hN hc hσ hs hq hL hv _ hz =>
    maxima_upper hε A b hN hc hσ hs hq hL hv hz⟩

end OracleCount.RegularSecond
