module
public import HaarRisk.HighTest
import Mathlib.Tactic

/-! A quadratic threshold for a prescribed logarithmic charge.
The Poisson Laplace transform at s² is O(1/s) for s ≤ √λ.
A dyadic recursion avoids summing over the shells explicitly. -/
open MeasureTheory ProbabilityTheory Filter Set Real
open scoped NNReal
noncomputable section
@[expose] public section
namespace OracleCount.HaarRisk
open GeneralPilot SharpRisk Information

private def kernel (l : ℝ≥0) (s : ℝ) (k : ℕ) := exp (-(s^2*occWeight l k))

private theorem kernel_le (l : ℝ≥0) (s : ℝ) (k : ℕ) : kernel l s k ≤ 1 := by
  unfold kernel occWeight
  exact exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))

private theorem kernel_int (l : ℝ≥0) (s : ℝ) : Integrable (kernel l s) (poissonMeasure l) := by
  refine Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable 1
    (ae_of_all _ fun k => ?_)
  rw [Real.norm_of_nonneg (show 0 ≤ kernel l s k from (exp_pos _).le)]
  exact kernel_le _ _ _

private theorem outer_kernel {l : ℝ≥0} {s : ℝ} (hl : 0 < (l:ℝ)) (hs : 0 < s)
    (k : ℕ) (hk : 2*√l/s ≤ |(k:ℝ)-l|) :
    kernel l s k ≤ (1/4) * kernel l (s/2) k := by
  have hh := pow_le_pow_left₀ (by positivity : 0 ≤ 2*√l/s) hk 2
  rw [div_pow,mul_pow,sq_sqrt hl.le,sq_abs,div_le_iff₀ (by positivity)] at hh
  have ht : 4 ≤ s^2 * occWeight l k := by
    rw [occWeight,← mul_div_assoc,le_div_iff₀ hl]
    linarith
  have he : exp (-3) ≤ 1/4 := by
    rw [exp_neg,inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [add_one_le_exp 3])
  refine le_trans ?_ (mul_le_mul_of_nonneg_right he (exp_pos _).le)
  unfold kernel
  rw [← exp_add,exp_le_exp]
  linarith

theorem poisson_laplace :
    ∃ H : ℝ, 0 < H ∧ ∀ (s : ℝ), 0 < s → ∀ l : ℝ≥0, s^2 ≤ (l:ℝ) →
      (∫ k, exp (-(s^2*occWeight l k)) ∂poissonMeasure l) ≤ H/s := by
  obtain ⟨H,hH,hwin⟩ := small_window
  have hH' : 0 < H := by linarith
  refine ⟨16*H,by positivity,fun s hs l hl => ?_⟩
  have hl' : 0 < (l:ℝ) := (sq_pos_of_pos hs).trans_le hl
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt s (by norm_num : (1:ℝ) < 2)
  change (∫ k, kernel l s k ∂poissonMeasure l) ≤ 16*H/s
  induction j generalizing s with
  | zero =>
    rw [pow_zero] at hj
    refine (integral_mono (kernel_int l s) (integrable_const 1) (kernel_le l s)).trans ?_
    rw [integral_const,probReal_univ,one_smul,le_div_iff₀ hs]
    linarith
  | succ j ih =>
    have hi := ih (s := s/2) (by positivity) (by nlinarith [sq_nonneg s])
      (by rw [pow_succ] at hj; linarith)
    let w := 2*√l/s
    have hw : 1 ≤ w := by
      unfold w
      rw [le_div_iff₀ hs]
      linarith [(Real.le_sqrt hs.le hl'.le).mpr hl]
    let U := {k : ℕ | |(k:ℝ)-l| ≤ w}
    have hu := (Set.to_countable U).measurableSet
    have h1 := (integrable_const (μ := poissonMeasure l) (1:ℝ)).indicator hu
    have h2 := (kernel_int l (s/2)).const_mul (1/4:ℝ)
    refine (integral_mono (kernel_int l s) (h1.add h2) ?_).trans ?_
    · intro k
      simp only [Pi.add_apply]
      by_cases hk : k ∈ U
      · rw [indicator_of_mem hk]
        exact (kernel_le _ _ _).trans (le_add_of_nonneg_right
          (mul_nonneg (by norm_num) (exp_pos _).le))
      rw [indicator_of_notMem hk,zero_add]
      exact outer_kernel hl' hs k (le_of_not_ge hk)
    · simp only [Pi.add_apply]
      rw [integral_add h1 h2,integral_indicator_const _ hu,smul_eq_mul,mul_one,integral_const_mul]
      refine (add_le_add (hwin l hl' w hw)
        (mul_le_mul_of_nonneg_left hi (by norm_num : (0:ℝ) ≤ 1/4))).trans_eq ?_
      unfold w
      field_simp
      ring

/-- The cutoff is uniform in the dictionary parameter z. The sample size
threshold can depend on z and the minimum scaled length τ. -/
theorem dict_test_quant {f : ℝ → ℝ} (hf : H1Density f) {d C : ℝ}
    (hd : 0 < d) (hC : 0 ≤ C) :
    ∃ K : ℝ, 0 < K ∧ ∀ z : ℝ, 1 ≤ z → ∀ τ : ℝ, 0 < τ →
    ∀ᶠ n : ℕ in atTop, ∀ L : Bins, (∃ B : Bins, FreePartition B ∧ L ⊆ B) →
    (∀ e ∈ L, τ ≤ widthScale n*(e.2-e.1) ∧ ∀ x ∈ Icc e.1 e.2, d ≤ f x) →
    K*z^2*widthScale n ≤ (L.card:ℝ) →
    (sampleLaw f n).real {X | widthScale n^2 * lossOf f X L ≤ C+1} ≤
      exp (-(log z+2)*L.card-widthScale n) := by
  obtain ⟨H,hH,hbound⟩ := poisson_laplace
  let A := H * exp 3
  let D := A^2 / (d/(C+1))
  have hA : 0 < A := by unfold A; positivity
  have hD : 0 < D := by unfold D; positivity
  refine ⟨D+2,by positivity,fun z hz τ hτ => ?_⟩
  have hz' : 0 < z := by linarith
  have hs : 0 < A*z := by positivity
  let r := D*z^2
  have hr : 0 < r := by unfold r; positivity
  have htilt (l : ℝ≥0) (hl : (A*z)^2 ≤ (l:ℝ)) :
      (∫ k, exp (log z+3 - r*(d/(C+1))*occWeight l k) ∂poissonMeasure l) ≤ 1 := by
    have heq : r*(d/(C+1)) = (A*z)^2 := by unfold r D; field_simp
    simp_rw [heq,sub_eq_add_neg,exp_add,exp_log hz']
    rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left (hbound _ hs l hl) (by positivity)).trans_eq ?_
    unfold A
    field_simp
  filter_upwards [local_test_of_tilt hf hd hC hr htilt τ hτ,
    scale_top.eventually (eventually_ge_atTop 0)] with n hn hm
  rintro L ⟨B,hb,hsub⟩ hL hc
  refine (hn B hb L hsub hL).trans (exp_le_exp.mpr ?_)
  have hh := mul_le_mul_of_nonneg_right (one_le_pow₀ (n := 2) hz) hm
  unfold r
  linarith only [hc,hh]

end OracleCount.HaarRisk
