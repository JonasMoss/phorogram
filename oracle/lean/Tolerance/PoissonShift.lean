module

public import Count.Moments
import Mathlib.Tactic

/-! # Lower bounds for Poisson probabilities

A Poisson variable of mean μ is within √λ of μ + c√λ with a probability that is bounded below, if μ
is λ/8 and λ is large. The proof compares two Poisson laws. -/

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.Tolerance

/-- The generating function. -/
theorem poisson_gen (r : ℝ≥0) {x : ℝ} (hx : 0 ≤ x) :
    Integrable (fun k : ℕ => x^k) (poissonMeasure r) ∧
      ∫ k, x^k ∂poissonMeasure r = exp (r*(x-1)) := by
  have h1 : HasSum (fun k : ℕ => exp (-(r:ℝ)) * (r:ℝ)^k/(k.factorial:ℝ) * x^k)
      (exp (r*(x-1))) := by
    have h2 := (NormedSpace.expSeries_div_hasSum_exp (r*x : ℝ)).mul_left (exp (-(r:ℝ)))
    rw [← exp_eq_exp_ℝ, ← exp_add] at h2
    rw [show (r:ℝ)*(x-1) = -r + r*x by ring]
    refine h2.congr_fun ?_
    intro k
    rw [mul_pow]; ring
  have h3 : Integrable (fun k : ℕ => x^k) (poissonMeasure r) := by
    rw [integrable_poissonMeasure_iff]
    refine h1.summable.congr fun k => ?_
    rw [Real.norm_of_nonneg (pow_nonneg hx k)]
  refine ⟨h3, ?_⟩
  rw [integral_poissonMeasure' h3, ← h1.tsum_eq]
  rfl

/-- The likelihood ratio of two Poisson laws. -/
theorem poisson_ratio {μ ν : ℝ≥0} (hμ : 0 < μ) (S : Set ℕ) :
    Integrable (S.indicator fun k : ℕ => exp ((μ:ℝ)-ν) * ((ν:ℝ)/μ)^k) (poissonMeasure μ) ∧
      (poissonMeasure ν).real S =
        ∫ k, S.indicator (fun k : ℕ => exp ((μ:ℝ)-ν) * ((ν:ℝ)/μ)^k) k ∂poissonMeasure μ := by
  have hμ' : (0:ℝ) < μ := hμ
  have hS : MeasurableSet S := .of_discrete
  have h1 := ((poisson_gen μ (x := (ν:ℝ)/μ) (by positivity)).1.const_mul
    (exp ((μ:ℝ)-ν))).indicator hS
  refine ⟨h1, ?_⟩
  have h2 : Integrable (S.indicator fun _ : ℕ => (1:ℝ)) (poissonMeasure ν) :=
    (integrable_const _).indicator hS
  rw [← integral_indicator_one hS, integral_poissonMeasure' h1]
  change ∫ k, S.indicator (fun _ : ℕ => (1:ℝ)) k ∂poissonMeasure ν = _
  rw [integral_poissonMeasure' h2]
  refine tsum_congr fun k => ?_
  by_cases hk : k ∈ S
  · rw [indicator_of_mem hk, indicator_of_mem hk, smul_eq_mul, smul_eq_mul, mul_one, exp_sub,
      exp_neg, exp_neg, div_pow]
    field_simp
  · rw [indicator_of_notMem hk, indicator_of_notMem hk, smul_zero, smul_zero]

theorem poisson_change {μ ν : ℝ≥0} (hμ : 0 < μ) {S : Set ℕ}
    (h : 3/4 ≤ (poissonMeasure ν).real S) :
    exp (-((ν:ℝ)-μ)^2/μ)/2 ≤ (poissonMeasure μ).real S := by
  have hμ' : (0:ℝ) < μ := hμ
  have hS : MeasurableSet S := .of_discrete
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = ((ν:ℝ)-μ)^2/μ := ⟨_, rfl⟩
  obtain ⟨h1, h2⟩ := poisson_ratio hμ (ν := ν) S
  let L (k : ℕ) : ℝ := exp ((μ:ℝ)-ν) * ((ν:ℝ)/μ)^k
  have h3 := poisson_gen μ (x := ((ν:ℝ)/μ)^2) (by positivity)
  have h4 (k : ℕ) : S.indicator L k ≤ exp κ * S.indicator (fun _ => (1:ℝ)) k +
      exp (-κ)/4*(exp ((μ:ℝ)-ν)^2 * (((ν:ℝ)/μ)^2)^k) := by
    have e1 : exp ((μ:ℝ)-ν)^2 * (((ν:ℝ)/μ)^2)^k = L k^2 := by
      simp only [L]; rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm k 2]
    rw [e1]
    by_cases hk : k ∈ S
    · rw [indicator_of_mem hk, indicator_of_mem hk, exp_neg]
      have h5 := exp_pos κ
      have h6 : exp κ * 1 + (exp κ)⁻¹/4*L k^2 - L k = (exp κ - L k/2)^2/exp κ := by
        field_simp; ring
      have h7 : 0 ≤ (exp κ - L k/2)^2/exp κ := by positivity
      linarith
    · rw [indicator_of_notMem hk, indicator_of_notMem hk]; positivity
  have h5 : Integrable (S.indicator fun _ : ℕ => (1:ℝ)) (poissonMeasure μ) :=
    (integrable_const _).indicator hS
  have h6 := integral_mono h1 ((h5.const_mul (exp κ)).add
    ((h3.1.const_mul (exp ((μ:ℝ)-ν)^2)).const_mul (exp (-κ)/4))) h4
  rw [← h2] at h6
  have h7 : ∫ k, (exp κ * S.indicator (fun _ => (1:ℝ)) k +
      exp (-κ)/4*(exp ((μ:ℝ)-ν)^2 * (((ν:ℝ)/μ)^2)^k)) ∂poissonMeasure μ =
      exp κ * (poissonMeasure μ).real S + 1/4 := by
    rw [integral_add (h5.const_mul _) ((h3.1.const_mul _).const_mul _), integral_const_mul,
      integral_const_mul, integral_const_mul, h3.2]
    congr 1
    · congr 1; exact integral_indicator_one hS
    · rw [← exp_nsmul, ← exp_add, div_mul_eq_mul_div, ← exp_add]
      have : -κ + (2 • ((μ:ℝ)-ν) + μ*(((ν:ℝ)/μ)^2-1)) = 0 := by
        rw [hκ]; simp only [nsmul_eq_mul]; field_simp; push_cast; ring
      rw [this, exp_zero]
  have h8 : 3/4 ≤ exp κ * (poissonMeasure μ).real S + 1/4 := by
    rw [← h7]; exact h.trans h6
  have h9 : exp (-((ν:ℝ)-μ)^2/μ) = (exp κ)⁻¹ := by rw [← exp_neg, hκ]; congr 1; ring
  rw [h9, inv_eq_one_div, div_div, div_le_iff₀ (by positivity)]
  linarith

/-- Chebyshev's inequality. -/
theorem poisson_cheb (ν : ℝ≥0) {a : ℝ} (ha : 0 < a) (h : 4*(ν:ℝ) ≤ a^2) :
    3/4 ≤ (poissonMeasure ν).real {k : ℕ | |(k:ℝ)-ν| ≤ a} := by
  obtain ⟨-, h1, -, h2⟩ := poisson_centered ν
  have h3 := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun k : ℕ => sq_nonneg ((k:ℝ)-ν))
    h1 (a^2)
  rw [h2] at h3
  have h4 : {k : ℕ | |(k:ℝ)-ν| ≤ a}ᶜ ⊆ {k : ℕ | a^2 ≤ ((k:ℝ)-ν)^2} := by
    intro k hk
    have h5 : a < |(k:ℝ)-ν| := not_le.mp hk
    change a^2 ≤ ((k:ℝ)-ν)^2
    rw [← sq_abs ((k:ℝ)-ν)]
    exact pow_le_pow_left₀ ha.le h5.le 2
  have h5 := measureReal_mono (μ := poissonMeasure ν) h4
  have h6 := probReal_add_probReal_compl (μ := poissonMeasure ν)
    (s := {k : ℕ | |(k:ℝ)-ν| ≤ a}) .of_discrete
  have h7 : (poissonMeasure ν).real {k : ℕ | a^2 ≤ ((k:ℝ)-ν)^2} ≤ 1/4 := by
    refine le_of_mul_le_mul_left ?_ (show 0 < a^2 by positivity)
    linarith
  linarith

/-- **The lower bound.** -/
theorem poisson_shift {lam c : ℝ} (hc : 64*|c| ≤ √lam) (h0 : 0 < lam) :
    exp (-(8*c^2))/2 ≤ (poissonMeasure (lam/8).toNNReal).real
      {k : ℕ | |(k:ℝ) - lam/8 - c*√lam| ≤ √lam} := by
  obtain ⟨s, hs⟩ : ∃ s, s = √lam := ⟨_, rfl⟩
  have hs0 : 0 < s := by rw [hs]; exact Real.sqrt_pos.mpr h0
  have hs2 : lam = s^2 := by rw [hs, Real.sq_sqrt h0.le]
  rw [← hs] at hc ⊢
  have hc1 := abs_le.mp (show |c| ≤ s/64 by linarith)
  have hν : 0 ≤ lam/8 + c*s := by rw [hs2]; nlinarith [hc1.1]
  have hμ' : ((lam/8).toNNReal : ℝ) = lam/8 := Real.coe_toNNReal _ (by linarith)
  have hν' : ((lam/8 + c*s).toNNReal : ℝ) = lam/8 + c*s := Real.coe_toNNReal _ hν
  have h1 := poisson_cheb (lam/8 + c*s).toNNReal hs0 (by
    rw [hν', hs2]; nlinarith [hc1.2])
  have h2 := poisson_change (μ := (lam/8).toNNReal) (by rw [Real.toNNReal_pos]; linarith) h1
  rw [hμ', hν'] at h2
  have e1 : -(lam/8 + c*s - lam/8)^2/(lam/8) = -(8*c^2) := by
    rw [hs2]; field_simp; ring
  rw [e1] at h2
  simpa only [sub_sub] using h2

end OracleCount.Tolerance
