module

public import TameBins.SureFlat
public import TameBins.SureSplit
public import TameBins.SparseProbCount
import Mathlib.Tactic

/-!
# The number of observations in a set

Both tails, for independent observations with any law: the number is within a factor `1 ± δ` of its
mean `ν`, off two events with probability `exp (-ν δ ^ 2 / 4)`.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace TameBins.Sure
open OracleCount

variable {n : ℕ} {P : Measure ℝ} [IsProbabilityMeasure P] {S : Set ℝ} {δ θ : ℝ}

/-- The generating function of the number of observations. -/
theorem tally_gen (hS : MeasurableSet S) (hθ : 0 < θ) :
    Integrable (fun X : Fin n → ℝ => θ ^ (tally X S : ℝ)) (OracleCount.sampleLaw n P) ∧
      (∫ X, θ ^ (tally X S : ℝ) ∂OracleCount.sampleLaw n P) ≤
        Real.exp ((θ - 1) * (n * P.real S)) := by
  classical
  let g : ℝ → ℝ := fun x => 1 + (θ - 1) * S.indicator (fun _ => (1 : ℝ)) x
  have hi : Integrable (S.indicator fun _ => (1 : ℝ)) P := (integrable_const 1).indicator hS
  have hg : Integrable g P := (integrable_const 1).add (hi.const_mul _)
  have h1 : ∀ X : Fin n → ℝ, θ ^ (tally X S : ℝ) = ∏ i, g (X i) := fun X => by
    have h2 : ∀ i, g (X i) = if X i ∈ S then θ else 1 := fun i => by
      by_cases h : X i ∈ S <;> simp [g, h]
    simp only [h2, Finset.prod_ite, Finset.prod_const, one_pow, mul_one, Real.rpow_natCast]
    rfl
  have h3 : ∫ x, g x ∂P = 1 + (θ - 1) * P.real S := by
    rw [integral_add (integrable_const 1) (hi.const_mul _), integral_const_mul,
      integral_indicator hS]
    simp
  simp only [h1]
  refine ⟨Integrable.fintype_prod fun _ => hg, ?_⟩
  unfold OracleCount.sampleLaw
  rw [integral_fintype_prod_eq_pow g, Fintype.card_fin, h3]
  have h4 : 0 ≤ 1 + (θ - 1) * P.real S := by
    have := measureReal_le_one (μ := P) (s := S)
    have := measureReal_nonneg (μ := P) (s := S)
    nlinarith
  have h5 : 1 + (θ - 1) * P.real S ≤ Real.exp ((θ - 1) * P.real S) := by
    linarith [Real.add_one_le_exp ((θ - 1) * P.real S)]
  refine (pow_le_pow_left₀ h4 h5 n).trans ?_
  rw [← Real.exp_natCast_mul]
  exact le_of_eq (by ring_nf)

theorem tally_many (hS : MeasurableSet S) (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    (OracleCount.sampleLaw n P).real {X | (1 + δ) * (n * P.real S) ≤ tally X S} ≤
      Real.exp (-(n * P.real S * δ ^ 2 / 4)) := by
  set ν := n * P.real S
  have hν : 0 ≤ ν := by positivity
  have hθ : (0 : ℝ) < 1 + δ / 2 := by linarith
  obtain ⟨g1, g2⟩ := tally_gen (n := n) (P := P) hS hθ
  have h2 := mul_meas_ge_le_integral_of_nonneg (.of_forall fun X => by positivity) g1
    ((1 + δ / 2) ^ ((1 + δ) * ν))
  have h3 : 0 < (1 + δ / 2) ^ ((1 + δ) * ν) := by positivity
  refine (measureReal_mono (s₂ := {X : Fin n → ℝ | (1 + δ / 2) ^ ((1 + δ) * ν) ≤
    (1 + δ / 2) ^ (tally X S : ℝ)}) (fun X hX => Real.rpow_le_rpow_of_exponent_le (by linarith) hX)
    (measure_ne_top _ _)).trans ?_
  refine (le_div_iff₀' h3).2 (h2.trans g2) |>.trans ?_
  rw [div_le_iff₀ h3, Real.rpow_def_of_pos hθ, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h4 : δ / 2 - δ ^ 2 / 8 ≤ Real.log (1 + δ / 2) := by
    have h5 := Real.le_log_one_add_of_nonneg (show 0 ≤ δ / 2 by linarith)
    refine le_trans ?_ h5
    rw [le_div_iff₀ (by linarith)]
    nlinarith [pow_nonneg h0 3, sq_nonneg δ]
  have h6 : δ / 2 + δ ^ 2 / 4 ≤ Real.log (1 + δ / 2) * (1 + δ) := by
    have := mul_le_mul_of_nonneg_right h4 (show 0 ≤ 1 + δ by linarith)
    nlinarith [mul_nonneg (sq_nonneg δ) (sub_nonneg.2 h1)]
  nlinarith [mul_le_mul_of_nonneg_right h6 hν]

theorem tally_few (hS : MeasurableSet S) (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    (OracleCount.sampleLaw n P).real {X | (tally X S : ℝ) ≤ (1 - δ) * (n * P.real S)} ≤
      Real.exp (-(n * P.real S * δ ^ 2 / 9)) := by
  set ν := n * P.real S
  have hν : 0 ≤ ν := by positivity
  have hθ : (0 : ℝ) < 1 - δ / 3 := by linarith
  obtain ⟨g1, g2⟩ := tally_gen (n := n) (P := P) hS hθ
  have h2 := mul_meas_ge_le_integral_of_nonneg (.of_forall fun X => by positivity) g1
    ((1 - δ / 3) ^ ((1 - δ) * ν))
  have h3 : 0 < (1 - δ / 3) ^ ((1 - δ) * ν) := by positivity
  refine (measureReal_mono (s₂ := {X : Fin n → ℝ | (1 - δ / 3) ^ ((1 - δ) * ν) ≤
    (1 - δ / 3) ^ (tally X S : ℝ)}) (fun X hX => Real.rpow_le_rpow_of_exponent_ge hθ (by linarith) hX)
    (measure_ne_top _ _)).trans ?_
  refine (le_div_iff₀' h3).2 (h2.trans g2) |>.trans ?_
  rw [div_le_iff₀ h3, Real.rpow_def_of_pos hθ, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h4 := Real.one_sub_inv_le_log_of_pos hθ
  have h5 : (1 - δ) * (1 - δ / 3)⁻¹ ≤ 1 - 2 * δ / 3 := by
    rw [← div_eq_mul_inv, div_le_iff₀ hθ]; nlinarith [sq_nonneg δ]
  have h7 : (1 - δ / 3)⁻¹ - 1 = δ / 3 * (1 - δ / 3)⁻¹ := by
    linear_combination mul_inv_cancel₀ hθ.ne'
  have h6 : -(δ / 3) + δ ^ 2 / 9 ≤ Real.log (1 - δ / 3) * (1 - δ) := by
    have h8 := mul_le_mul_of_nonneg_right h4 (show 0 ≤ 1 - δ by linarith)
    have h9 := mul_le_mul_of_nonneg_left h5 (show 0 ≤ δ / 3 by linarith)
    have h10 : (1 - (1 - δ / 3)⁻¹) * (1 - δ) = -(δ / 3 * ((1 - δ) * (1 - δ / 3)⁻¹)) := by
      rw [show 1 - (1 - δ / 3)⁻¹ = -((1 - δ / 3)⁻¹ - 1) by ring, h7]; ring
    rw [h10] at h8
    nlinarith [sq_nonneg δ]
  nlinarith [mul_le_mul_of_nonneg_right h6 hν]

/-- **Both tails**, for a mean `ν ≥ 1`: the error is at most `ν ^ (2 / 3)`. -/
theorem tally_dev (hS : MeasurableSet S) (h : 1 ≤ n * P.real S) :
    (OracleCount.sampleLaw n P).real {X | (n * P.real S) ^ (2 / 3 : ℝ) <
      |(tally X S : ℝ) - n * P.real S|} ≤ 2 * Real.exp (-((n * P.real S) ^ (1 / 3 : ℝ) / 9)) := by
  set ν := n * P.real S
  have hν : 0 < ν := by linarith
  set δ := ν ^ (-(1 / 3) : ℝ)
  have h0 : 0 ≤ δ := by positivity
  have h1 : δ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos h (by norm_num)
  have h2 : ν * δ = ν ^ (2 / 3 : ℝ) := by
    nth_rewrite 1 [← Real.rpow_one ν]
    rw [← Real.rpow_add hν]; norm_num
  have h3 : ν * δ ^ 2 = ν ^ (1 / 3 : ℝ) := by
    rw [sq, ← mul_assoc, h2, ← Real.rpow_add hν]; norm_num
  have h4 := tally_many (n := n) (P := P) hS h0 h1
  have h5 := tally_few (n := n) (P := P) hS h0 h1
  rw [h3] at h4 h5
  have h6 : Real.exp (-(ν ^ (1 / 3 : ℝ) / 4)) ≤ Real.exp (-(ν ^ (1 / 3 : ℝ) / 9)) := by
    refine Real.exp_le_exp.2 ?_
    have : 0 ≤ ν ^ (1 / 3 : ℝ) := by positivity
    linarith
  refine (measureReal_mono (fun X hX => ?_) (measure_ne_top _ _)).trans
    ((measureReal_union_le _ _).trans ((add_le_add (h4.trans h6) h5).trans_eq (two_mul _).symm))
  have hX : ν ^ (2 / 3 : ℝ) < |(tally X S : ℝ) - ν| := hX
  rcases lt_abs.1 hX with h7 | h7
  · refine .inl (show (1 + δ) * ν ≤ _ from ?_); linarith
  · refine .inr (show _ ≤ (1 - δ) * ν from ?_); linarith

end TameBins.Sure
