module

public import TwoNormal.TieLaw
public import Mathlib.MeasureTheory.Measure.LevyConvergence
public import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Tactic

/-!
# A binomial number is near its mean with a fixed probability

The set `S n` has a small probability `q n`, but `n * q n` tends to infinity. Then the number of
observations in `S n`, centred and divided by `b n` of the order `√(n q)`, has a normal limit
(`count_clt`). So it lies in each neighbourhood of 0 with a probability that is bounded below
(`count_ball`).
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
@[expose] public section
namespace TwoNormal
open OracleCount (iidLaw inside mem_inside)

variable {q s : ℝ} {n : ℕ}

/-- The characteristic function of one centred indicator. -/
def oneChar (q s : ℝ) : ℂ := q * Complex.exp (((s * (1 - q) : ℝ) : ℂ) * Complex.I) +
  (1 - q) * Complex.exp (((-(s * q) : ℝ) : ℂ) * Complex.I)

/-- The error in the second order expansion of the exponential. -/
theorem exp_three {x : ℝ} (hx : |x| ≤ 1) :
    ‖Complex.exp ((x : ℂ) * Complex.I) - (1 + x * Complex.I - x ^ 2 / 2)‖ ≤ |x| ^ 3 := by
  have e : ‖(x : ℂ) * Complex.I‖ = |x| := by simp
  have h := Complex.exp_bound (x := (x : ℂ) * Complex.I) (e.trans_le hx) (n := 3) (by norm_num)
  rw [e] at h
  have e2 : ∑ m ∈ Finset.range 3, ((x : ℂ) * Complex.I) ^ m / (m.factorial : ℂ) =
      1 + x * Complex.I - x ^ 2 / 2 := by
    simp [Finset.sum_range_succ, Nat.factorial, mul_pow]; ring
  rw [e2] at h
  refine h.trans (mul_le_of_le_one_right (by positivity) ?_)
  norm_num [Nat.factorial]

theorem oneChar_near (h0 : 0 ≤ q) (h1 : q ≤ 1) (hs : |s| ≤ 1) :
    ‖oneChar q s - 1 + ((s ^ 2 * (q * (1 - q)) / 2 : ℝ) : ℂ)‖ ≤ 2 * (q * |s| ^ 3) := by
  have g := sub_nonneg.2 h1
  have a1 : |s * (1 - q)| ≤ |s| := by
    rw [abs_mul, abs_of_nonneg g]; exact mul_le_of_le_one_right (abs_nonneg _) (by linarith)
  have a2 : |-(s * q)| = |s| * q := by rw [abs_neg, abs_mul, abs_of_nonneg h0]
  have a3 : |s| * q ≤ 1 := (mul_le_of_le_one_right (abs_nonneg _) h1).trans hs
  have b1 := exp_three (a1.trans hs)
  have b2 := exp_three (a2.trans_le a3)
  rw [a2] at b2
  have e : oneChar q s - 1 + ((s ^ 2 * (q * (1 - q)) / 2 : ℝ) : ℂ) =
      (q : ℂ) * (Complex.exp (((s * (1 - q) : ℝ) : ℂ) * Complex.I) -
        (1 + (s * (1 - q) : ℝ) * Complex.I - (s * (1 - q) : ℝ) ^ 2 / 2)) +
      ((1 - q : ℝ) : ℂ) * (Complex.exp (((-(s * q) : ℝ) : ℂ) * Complex.I) -
        (1 + (-(s * q) : ℝ) * Complex.I - (-(s * q) : ℝ) ^ 2 / 2)) := by
    rw [oneChar]; push_cast; ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg h0,
    Real.norm_of_nonneg g, two_mul]
  refine add_le_add ?_ ?_
  · refine mul_le_mul_of_nonneg_left (b1.trans ?_) h0
    exact pow_le_pow_left₀ (abs_nonneg _) a1 3
  · refine (mul_le_mul_of_nonneg_left b2 g).trans ((mul_le_of_le_one_left (by positivity)
      (by linarith)).trans ?_)
    have : q ^ 3 ≤ q := by simpa using pow_le_pow_of_le_one h0 h1 (show 1 ≤ 3 by norm_num)
    rw [mul_pow, mul_comm]; gcongr

/-- **The characteristic function of the centred number of observations in a set.** -/
theorem count_char {μ : Measure ℝ} [IsProbabilityMeasure μ] {S : Set ℝ} (hS : MeasurableSet S)
    (n : ℕ) (s : ℝ) : ∫ X, Complex.exp (((s * ((inside X S).card - n * μ.real S) : ℝ) : ℂ) *
      Complex.I) ∂iidLaw μ n = oneChar (μ.real S) s ^ n := by
  classical
  set q := μ.real S
  let g (x : ℝ) : ℂ := S.indicator (fun _ => Complex.exp (((s * (1 - q) : ℝ) : ℂ) * Complex.I)) x +
    Sᶜ.indicator (fun _ => Complex.exp (((-(s * q) : ℝ) : ℂ) * Complex.I)) x
  have e (X : Fin n → ℝ) : Complex.exp (((s * ((inside X S).card - n * q) : ℝ) : ℂ) *
      Complex.I) = ∏ i, g (X i) := by
    have h1 : ∀ x, g x = Complex.exp (((s * ((if x ∈ S then 1 else 0) - q) : ℝ) : ℂ) *
        Complex.I) := fun x => by
      by_cases h : x ∈ S <;> simp [g, h]
    have h2 : ((inside X S).card : ℝ) - n * q = ∑ i, ((if X i ∈ S then (1 : ℝ) else 0) - q) := by
      rw [Finset.sum_sub_distrib, Finset.sum_boole]; simp [inside]
    simp only [h1]
    rw [← Complex.exp_sum, h2, Finset.mul_sum, Complex.ofReal_sum, Finset.sum_mul]
  simp only [e]
  rw [iidLaw, integral_fintype_prod_eq_prod (𝕜 := ℂ) (μ := fun _ : Fin n => μ) fun _ => g]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  simp only [g]
  rw [integral_add ((integrable_const _).indicator hS) ((integrable_const _).indicator hS.compl),
    integral_indicator_const _ hS, integral_indicator_const _ hS.compl, measureReal_compl hS,
    oneChar]
  simp [q]

section limit
variable {μ : ℕ → Measure ℝ} [∀ n, IsProbabilityMeasure (μ n)] {S : ℕ → Set ℝ} {b : ℕ → ℝ} {v : ℝ≥0}

/-- The centred number of observations in the set, divided by `b n`. -/
def scaled (μ : ℕ → Measure ℝ) (S : ℕ → Set ℝ) (b : ℕ → ℝ) (n : ℕ) (X : Fin n → ℝ) : ℝ :=
  ((inside X (S n)).card - n * (μ n).real (S n)) / b n

omit [∀ n, IsProbabilityMeasure (μ n)] in
theorem measurable_scaled (hS : ∀ n, MeasurableSet (S n)) (n : ℕ) :
    Measurable (scaled μ S b n) := by
  have h : Measurable fun X : Fin n → ℝ => ((inside X (S n)).card : ℝ) :=
    (measurable_of_countable (fun j : ℕ => (j : ℝ))).comp (measurable_card (hS n))
  exact (h.sub_const _).div_const _

/-- The law of the scaled number. -/
def scaledLaw (μ : ℕ → Measure ℝ) [∀ n, IsProbabilityMeasure (μ n)] (b : ℕ → ℝ)
    (hS : ∀ n, MeasurableSet (S n)) (n : ℕ) : ProbabilityMeasure ℝ :=
  ⟨(iidLaw (μ n) n).map (scaled μ S b n),
    (Measure.isProbabilityMeasure_map_iff (measurable_scaled hS n).aemeasurable).2 inferInstance⟩

/-- The normal law with mean 0. -/
def normalLaw (v : ℝ≥0) : ProbabilityMeasure ℝ := ⟨gaussianReal 0 v, inferInstance⟩

/-- **The normal limit.** -/
theorem count_clt (hS : ∀ n, MeasurableSet (S n)) (hq : Tendsto (fun n => (μ n).real (S n)) atTop
    (𝓝 0)) (hb : Tendsto b atTop atTop)
    (hv : Tendsto (fun n : ℕ => n * (μ n).real (S n) / b n ^ 2) atTop (𝓝 v)) :
    Tendsto (scaledLaw μ b hS) atTop (𝓝 (normalLaw v)) := by
  rw [ProbabilityMeasure.tendsto_iff_tendsto_charFun]
  intro t
  have e (n : ℕ) : charFun (scaledLaw μ b hS n : Measure ℝ) t =
      (1 + (oneChar ((μ n).real (S n)) (t / b n) - 1)) ^ n := by
    rw [add_sub_cancel, ← count_char (hS n) n, scaledLaw, ProbabilityMeasure.coe_mk,
      charFun_apply_real, integral_map (measurable_scaled hS n).aemeasurable (by fun_prop)]
    refine integral_congr_ae (.of_forall fun X => ?_)
    simp only [scaled]; push_cast; congr 1; ring
  have e2 : charFun (gaussianReal 0 v) t = Complex.exp (((-(t ^ 2 * v / 2) : ℝ) : ℂ)) := by
    rw [charFun_gaussianReal]; push_cast; congr 1; ring
  simp only [e]
  rw [normalLaw, ProbabilityMeasure.coe_mk, e2]
  refine Complex.tendsto_one_add_pow_exp_of_tendsto ?_
  have hi : Tendsto (fun n => (b n)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hb
  -- the main term
  have h1 : Tendsto (fun n : ℕ => -(t ^ 2 * (n * (μ n).real (S n) / b n ^ 2 *
      (1 - (μ n).real (S n))) / 2)) atTop (𝓝 (-(t ^ 2 * v / 2))) := by
    simpa using (((hv.mul (hq.const_sub 1)).const_mul (t ^ 2)).div_const 2).neg
  -- the error
  have h2 : Tendsto (fun n : ℕ => 2 * |t| ^ 3 * (n * (μ n).real (S n) / b n ^ 2 * (b n)⁻¹)) atTop
      (𝓝 0) := by simpa using (hv.mul hi).const_mul (2 * |t| ^ 3)
  have h3 := (Complex.continuous_ofReal.tendsto _).comp h1
  refine tendsto_of_tendsto_of_dist h3 (squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ h2)
  filter_upwards [hb.eventually_ge_atTop (|t| + 1)] with n hn
  have b0 : 0 < b n := by linarith [abs_nonneg t]
  have hs : |t / b n| ≤ 1 := by
    rw [abs_div, abs_of_pos b0]; exact div_le_one_of_le₀ (by linarith) b0.le
  have h4 := oneChar_near (q := (μ n).real (S n)) measureReal_nonneg measureReal_le_one hs
  have h5 := mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg (α := ℝ) n)
  rw [dist_comm, dist_eq_norm]
  refine le_of_eq_of_le ?_ (h5.trans_eq ?_)
  · rw [← Complex.norm_natCast, ← norm_mul]
    congr 1
    simp only [Function.comp_apply]
    have : (b n : ℂ) ≠ 0 := by exact_mod_cast b0.ne'
    push_cast; field_simp; ring
  · rw [abs_div, abs_of_pos b0]; field_simp

/-- **Near the mean with a fixed probability.** -/
theorem count_ball (hS : ∀ n, MeasurableSet (S n)) (hq : Tendsto (fun n => (μ n).real (S n)) atTop
    (𝓝 0)) (hb : Tendsto b atTop atTop) (hv0 : v ≠ 0)
    (hv : Tendsto (fun n : ℕ => n * (μ n).real (S n) / b n ^ 2) atTop (𝓝 v)) {ρ : ℝ}
    (hρ : 0 < ρ) : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, c ≤ (iidLaw (μ n) n).real
      {X | |((inside X (S n)).card : ℝ) - n * (μ n).real (S n)| < ρ * b n} := by
  have h1 := ProbabilityMeasure.le_liminf_measure_open_of_tendsto (count_clt hS hq hb hv)
    (isOpen_Ioo (a := -ρ) (b := ρ))
  have hpos : 0 < gaussianReal 0 v (Ioo (-ρ) ρ) := by
    have := (gaussianReal_absolutelyContinuous' 0 hv0)
    refine pos_iff_ne_zero.2 fun h => ?_
    have h2 := this h
    simp only [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at h2
    linarith
  obtain ⟨c, c0, c1⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hpos
  refine ⟨c, by exact_mod_cast c0, ?_⟩
  filter_upwards [eventually_lt_of_lt_liminf (c1.trans_le h1), hb.eventually_gt_atTop 0]
    with n hn b0
  rw [scaledLaw, ProbabilityMeasure.coe_mk, Measure.map_apply (measurable_scaled hS n)
    measurableSet_Ioo] at hn
  have h3 : scaled μ S b n ⁻¹' Ioo (-ρ) ρ =
      {X | |((inside X (S n)).card : ℝ) - n * (μ n).real (S n)| < ρ * b n} := by
    ext X
    simp only [mem_preimage, scaled, mem_Ioo, mem_ofPred_eq, abs_lt]
    rw [lt_div_iff₀ b0, div_lt_iff₀ b0, neg_mul]
  rw [h3] at hn
  exact ENNReal.toReal_mono (measure_ne_top _ _) hn.le

end limit

end TwoNormal
