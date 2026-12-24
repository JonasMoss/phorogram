module

public import Mathlib.MeasureTheory.Integral.Pi
public import CountClt.WindowMoments
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-! # One-bin exponential test for occupancy and standardized squared count error

The tilt is uniform in the expected bin count. A small mean needs only
the separation of positive counts from zero. Above one half we use
the second and fourth standardized moments, with no tail assumptions.
-/
open MeasureTheory Real
noncomputable section
@[expose] public section
namespace OracleCount.HaarRisk

def occCoeff (d : ℝ) := d/(1+10*d)
def occTime (d : ℝ) := log (1+occCoeff d/2)
def occWeight (l k : ℝ) := (k-l)^2/l
def occTest (d l k : ℝ) :=
  exp ((if 0 < k then occTime d else 0) - d*occWeight l k)

variable {d l k w : ℝ}

theorem occCoeff_pos (hd : 0 < d) : 0 < occCoeff d := by
  unfold occCoeff
  positivity

theorem occTime_pos (hd : 0 < d) : 0 < occTime d :=
  log_pos (lt_add_of_pos_right _ (half_pos (occCoeff_pos hd)))

theorem occTime_le (hd : 0 < d) : occTime d ≤ d/2 := by
  have hc : occCoeff d ≤ d := div_le_self hd.le (by linarith)
  unfold occTime
  linarith [log_le_sub_one_of_pos (by have := occCoeff_pos hd; positivity :
    0 < 1 + occCoeff d / 2)]

theorem occWeight_nonneg (hl : 0 < l) (k : ℝ) : 0 ≤ occWeight l k :=
  div_nonneg (sq_nonneg _) hl.le

/-- A quadratic bound on the Laplace transform integrand. Below 10
use exp(dw) ≥ 1 + dw, and above 10 use the constant bound 1. -/
theorem occ_laplace (hd : 0 < d) (hw : 0 ≤ w) :
    exp (-(d*w)) ≤ 1 - occCoeff d * (w-w^2/10) := by
  have hc := occCoeff_pos hd
  rcases le_total w 10 with h|h
  · have hlin : occCoeff d * (1+d*w) ≤ d := by
      rw [occCoeff, div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < 1+10*d)]
      nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg d)]
    calc
      _ ≤ (1+d*w)⁻¹ := by
        rw [exp_neg]
        simpa only [one_div] using one_div_le_one_div_of_le (by positivity : 0 < 1+d*w)
          (by linarith [add_one_le_exp (d*w)] : 1+d*w ≤ exp (d*w))
      _ ≤ 1-occCoeff d*w := by
        rw [inv_eq_one_div, div_le_iff₀ (by positivity : 0 < 1+d*w)]
        linarith [mul_le_mul_of_nonneg_right hlin hw]
      _ ≤ _ := by linarith [mul_nonneg hc.le (sq_nonneg w)]
  · have hsmall : w-w^2/10 ≤ 0 := by nlinarith
    refine (exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hd.le hw))).trans ?_
    linarith [mul_nonpos_of_nonneg_of_nonpos hc.le hsmall]

theorem occTest_small (hd : 0 < d) (hl : 0 < l) (hsmall : l ≤ 1/2)
    (hocc : k = 0 ∨ 1 ≤ k) : occTest d l k ≤ 1 := by
  rw [occTest, exp_le_one_iff, sub_nonpos]
  rcases hocc with rfl|hk
  · rw [ite_eq_right (lt_irrefl _)]
    exact mul_nonneg hd.le (occWeight_nonneg hl 0)
  rw [ite_eq_left (by linarith : 0 < k)]
  have hw : 1/2 ≤ occWeight l k := by
    rw [occWeight,le_div_iff₀ hl]
    nlinarith [show 1/2 ≤ k-l by linarith]
  exact (occTime_le hd).trans (by linarith [mul_le_mul_of_nonneg_left hw hd.le])

theorem occTest_upper (hd : 0 < d) (hl : 0 < l) (k : ℝ) :
    occTest d l k ≤ 1+occCoeff d/2 - occCoeff d * (occWeight l k-occWeight l k^2/10) := by
  have hw := occWeight_nonneg hl k
  have hc := occCoeff_pos hd
  have ht : (if 0 < k then occTime d else 0) ≤ occTime d := by
    split
    · exact le_rfl
    · exact (occTime_pos hd).le
  calc
    _ ≤ exp (occTime d - d*occWeight l k) := exp_le_exp.mpr (sub_le_sub ht le_rfl)
    _ = (1 + occCoeff d/2) * exp (-(d*occWeight l k)) := by
      rw [sub_eq_add_neg, exp_add, occTime, exp_log (by positivity)]
    _ ≤ _ := by
      have he := exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hd.le hw))
      linarith [occ_laplace hd hw, mul_le_mul_of_nonneg_left he hc.le]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {K : Ω → ℝ}

theorem occTest_integrable (hd : 0 < d) (hl : 0 < l) (hk : Measurable K) :
    Integrable (fun x => occTest d l (K x)) μ := by
  refine Integrable.of_mem_Icc 0 (exp (occTime d)) ?_ (ae_of_all _ fun x => ?_)
  · unfold occTest occWeight
    apply Measurable.aemeasurable
    exact ((Measurable.ite (measurableSet_lt measurable_const hk) measurable_const
      measurable_const).sub (by fun_prop)).exp
  · refine ⟨(exp_pos _).le, exp_le_exp.mpr ?_⟩
    refine (sub_le_self _ (mul_nonneg hd.le (occWeight_nonneg hl (K x)))).trans ?_
    split
    · exact le_rfl
    · exact (occTime_pos hd).le

theorem occTest_le_one (hd : 0 < d) (hl : 0 < l) (hk : Measurable K)
    (hocc : ∀ x, K x = 0 ∨ 1 ≤ K x)
    (hm : 1/2 ≤ l → (∫ x, occWeight l (K x) ∂μ) = 1 ∧
      Integrable (fun x => occWeight l (K x)^2) μ ∧
      (∫ x, occWeight l (K x)^2 ∂μ) ≤ 5) :
    (∫ x, occTest d l (K x) ∂μ) ≤ 1 := by
  have hi := occTest_integrable (μ := μ) hd hl hk
  rcases le_total l (1/2) with h|h
  · exact (integral_mono hi (integrable_const 1)
      (fun x => occTest_small hd hl h (hocc x))).trans_eq (by simp)
  obtain ⟨h1,hi2,h2⟩ := hm h
  have hi1 : Integrable (fun x => occWeight l (K x)) μ := by
    by_contra hn
    rw [integral_undef hn] at h1
    norm_num at h1
  have hs : Integrable (fun x => occWeight l (K x)-occWeight l (K x)^2/10) μ :=
    hi1.sub (hi2.div_const 10)
  have hu := integral_mono hi ((integrable_const (1+occCoeff d/2)).sub
    (hs.const_mul (occCoeff d))) (fun x => occTest_upper hd hl (K x))
  simp only [Pi.sub_apply] at hu
  rw [integral_sub (integrable_const _) (hs.const_mul _), integral_const, probReal_univ,
    one_smul, integral_const_mul, integral_sub hi1 (hi2.div_const 10), h1,
    integral_div] at hu
  linarith [mul_le_mul_of_nonneg_left h2 (occCoeff_pos hd).le]

open ProbabilityTheory
open scoped NNReal

/-- The uniform bound for all Poisson means, including degenerate bins. -/
theorem poisson_occTest (hd : 0 < d) (r : ℝ≥0) :
    (∫ k, occTest d r k ∂poissonMeasure r) ≤ 1 := by
  rcases eq_or_ne r 0 with rfl|hr
  · rw [integral_poissonMeasure, tsum_eq_single 0]
    · simp [occTest,occWeight]
    intro k hk
    simp [zero_pow hk]
  have hl : 0 < (r:ℝ) := by exact_mod_cast (pos_of_ne_zero hr)
  apply occTest_le_one (K := fun k : ℕ => (k:ℝ)) hd hl (measurable_of_countable _)
  · intro k
    rcases k.eq_zero_or_pos with rfl|hk
    · exact Or.inl Nat.cast_zero
    · exact Or.inr (by exact_mod_cast hk)
  intro h
  obtain ⟨_,_,_,h2⟩ := poisson_centered r
  obtain ⟨hi4,h4⟩ := CLT.poisson_centered_four r
  have hw (k : ℕ) : occWeight r k ^ 2 = ((k:ℝ)-r)^4/(r:ℝ)^2 := by
    rw [occWeight, div_pow, ← pow_mul]
  refine ⟨?_,?_,?_⟩
  · rw [show (fun k : ℕ => occWeight r k) = (fun k : ℕ => ((k:ℝ)-r)^2/(r:ℝ)) from rfl,
      integral_div, h2, div_self hl.ne']
  · simp_rw [hw]
    exact hi4.div_const _
  · simp_rw [hw]
    rw [integral_div, h4, div_le_iff₀ (by positivity : 0 < (r:ℝ)^2)]
    nlinarith

/-- Sum of standardized errors and occupied-bin count for independent Poisson bins. -/
theorem poisson_occTest_pi {ι : Type*} [Fintype ι] (hd : 0 < d) (r : ι → ℝ≥0) :
    (∫ k : ι → ℕ, exp (occTime d * ((Finset.univ.filter (fun i => 0 < k i)).card : ℝ)
       - d * ∑ i, occWeight (r i) (k i)) ∂Measure.pi (fun i => poissonMeasure (r i))) ≤ 1 := by
  have he (k : ι → ℕ) : exp (occTime d * ((Finset.univ.filter (fun i => 0 < k i)).card : ℝ)
      - d * ∑ i, occWeight (r i) (k i)) = ∏ i, occTest d (r i) (k i) := by
    unfold occTest
    rw [← Real.exp_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite]
    simp [mul_comm]
  simp_rw [he]
  rw [integral_fintype_prod_eq_prod (fun i (k : ℕ) => occTest d (r i) k)]
  exact Finset.prod_le_one₀ (fun i _ => integral_nonneg fun _ => (exp_pos _).le)
    (fun i _ => poisson_occTest hd _)

end OracleCount.HaarRisk
