/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
/- Modified: excerpt of google-deepmind/formal-papers, PaperLib/Probability/Concentration/MultiplicativeChernoff.lean, reduced to the
declarations needed here. See vendor/kmt/README.md. -/
module

public import Mathlib.Probability.Distributions.Binomial
public import PaperLib.Probability.Concentration.Bennett
import TauCeti.Probability.Distributions.Bernoulli.Basic
import TauCeti.Probability.Distributions.Binomial.Basic
import TauCeti.Probability.Moments.Basic

public section

open MeasureTheory Real Set

open scoped ProbabilityTheory unitInterval NNReal ENNReal

namespace ProbabilityTheory

section UnitIntervalMGF

/-- **Pointwise unit-interval chord bound**: by convexity of `Real.exp`, for every `x ∈ [0, 1]`
and every tilt `t : ℝ` (both nonnegative and nonpositive), `exp (t * x) ≤ 1 + x * (exp t - 1)`. -/
theorem exp_mul_le_one_add_mul_exp_sub_one {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) :
    Real.exp (t * x) ≤ 1 + x * (Real.exp t - 1) := by
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ t)
    (sub_nonneg.mpr hx.2) hx.1 (sub_add_cancel 1 x)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hconv
  calc
    Real.exp (t * x) = Real.exp (x * t) := by rw [mul_comm]
    _ ≤ 1 - x + x * Real.exp t := hconv
    _ = 1 + x * (Real.exp t - 1) := by ring

section SingleVariable

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : Ω → ℝ}

/-- **Single-variable linear MGF bound on `[0, 1]`**: if `X` is a.e. measurable on a probability
space `(Ω, μ)` with `X ω ∈ [0, 1]` a.e., then for all `t : ℝ` (with integrability given by
`ProbabilityTheory.integrable_exp_mul_of_mem_Icc`), `mgf X μ t ≤ 1 + μ[X] * (exp t - 1)`. -/
theorem mgf_le_one_add_integral_mul_exp_sub_one (hX : AEMeasurable X μ)
    (h01 : ∀ᵐ ω ∂μ, X ω ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) :
    mgf X μ t ≤ 1 + μ[X] * (Real.exp t - 1) := by
  have hXi : Integrable X μ := Integrable.of_mem_Icc 0 1 hX h01
  have hpt : ∀ᵐ ω ∂μ, Real.exp (t * X ω) ≤ 1 + X ω * (Real.exp t - 1) :=
    h01.mono fun _ hω ↦ exp_mul_le_one_add_mul_exp_sub_one hω t
  have hint_rhs : Integrable (fun ω ↦ 1 + X ω * (Real.exp t - 1)) μ :=
    (integrable_const 1).add (hXi.mul_const (Real.exp t - 1))
  calc
    mgf X μ t ≤ ∫ ω, (1 + X ω * (Real.exp t - 1)) ∂μ :=
      integral_mono_ae (integrable_exp_mul_of_mem_Icc hX h01) hint_rhs hpt
    _ = 1 + μ[X] * (Real.exp t - 1) := by
      rw [integral_add (integrable_const 1) (hXi.mul_const _), integral_mul_const]
      simp

/-- **Single-variable Poissonian MGF bound on `[0, 1]`**: if `X` is a.e. measurable on a
probability space `(Ω, μ)` with `X ω ∈ [0, 1]` a.e., then `mgf X μ t ≤ exp (μ[X] * (exp t - 1))`
for all `t : ℝ`. -/
theorem mgf_le_exp_integral_mul_exp_sub_one (hX : AEMeasurable X μ)
    (h01 : ∀ᵐ ω ∂μ, X ω ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) :
    mgf X μ t ≤ Real.exp (μ[X] * (Real.exp t - 1)) :=
  (mgf_le_one_add_integral_mul_exp_sub_one hX h01 t).trans
    (by linarith [Real.add_one_le_exp (μ[X] * (Real.exp t - 1))])

end SingleVariable

end UnitIntervalMGF

namespace iIndepFun

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {X : ι → Ω → ℝ}

private lemma sum_integral_nonneg_of_ae_mem_Icc {s : Finset ι}
    (h01 : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ ∑ i ∈ s, μ[X i] :=
  Finset.sum_nonneg fun i hi ↦ integral_nonneg_of_ae ((h01 i hi).mono fun _ hω ↦ hω.1)

/-- **Exponential integrability of independent `[0, 1]` sums across `ℝ`**: if `(X i)` is mutually
independent on `(Ω, μ)` and each `X i` (`i ∈ s`) is a.e. measurable with values in `[0, 1]` a.e.,
then `ω ↦ exp (t * ∑ i ∈ s, X i ω)` is `μ`-integrable for every `t : ℝ`. -/
theorem integrable_exp_mul_sum_of_ae_mem_Icc (h_indep : iIndepFun X μ) {s : Finset ι}
    (hX : ∀ i ∈ s, AEMeasurable (X i) μ)
    (h01 : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) :
    Integrable (fun ω ↦ Real.exp (t * ∑ i ∈ s, X i ω)) μ := by
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  exact h_indep.integrable_exp_mul_fun_sum fun i hi ↦
    integrable_exp_mul_of_mem_Icc (hX i hi) (h01 i hi)

/-- **Poissonian MGF bound for independent `[0, 1]` sums**: if `(X i)` is mutually independent on
`(Ω, μ)` and for each `i ∈ s`, `X i` is a.e. measurable with `X i ω ∈ [0, 1]` a.e., then for all
`t : ℝ`, `mgf (fun ω ↦ ∑ i ∈ s, X i ω) μ t ≤ exp ((∑ i ∈ s, μ[X i]) * (exp t - 1))`. -/
theorem mgf_sum_le_exp_mul_exp_sub_one (h_indep : iIndepFun X μ) {s : Finset ι}
    (hX : ∀ i ∈ s, AEMeasurable (X i) μ)
    (h01 : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) :
    mgf (fun ω ↦ ∑ i ∈ s, X i ω) μ t ≤
      Real.exp ((∑ i ∈ s, μ[X i]) * (Real.exp t - 1)) := by
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  rw [h_indep.mgf_sum_of_aemeasurable hX, Finset.sum_mul, Real.exp_sum]
  exact Finset.prod_le_prod₀ (fun _i _hi ↦ mgf_nonneg) fun i hi ↦
    mgf_le_exp_integral_mul_exp_sub_one (hX i hi) (h01 i hi) t

/-- **Upper-tail Bennett-rate multiplicative Chernoff bound**: for mutually independent `[0, 1]`
variables `(X i)_{i ∈ s}` with total expectation `m = ∑ i ∈ s, μ[X i] ≥ 0` (including `m = 0`) and
every `δ ≥ 0`, `μ.real {ω | (1 + δ) * m ≤ ∑ i ∈ s, X i ω} ≤ exp (-m * bennettRate δ)`. -/
theorem measureReal_sum_ge_one_add_mul_le_exp_bennettRate (h_indep : iIndepFun X μ)
    {s : Finset ι} {δ : ℝ} (hX : ∀ i ∈ s, AEMeasurable (X i) μ)
    (h01 : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0 : ℝ) 1) (hδ : 0 ≤ δ) :
    μ.real {ω | (1 + δ) * (∑ i ∈ s, μ[X i]) ≤ ∑ i ∈ s, X i ω} ≤
      Real.exp (-(∑ i ∈ s, μ[X i]) * bennettRate δ) := by
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  set m : ℝ := ∑ i ∈ s, μ[X i]
  have h1d : 0 < 1 + δ := by linarith
  set t : ℝ := Real.log (1 + δ)
  have ht : 0 ≤ t := Real.log_nonneg (by linarith)
  calc
    μ.real {ω | (1 + δ) * m ≤ ∑ i ∈ s, X i ω}
      ≤ Real.exp (-t * ((1 + δ) * m)) * mgf (fun ω ↦ ∑ i ∈ s, X i ω) μ t :=
        measure_ge_le_exp_mul_mgf ((1 + δ) * m) ht
          (h_indep.integrable_exp_mul_sum_of_ae_mem_Icc hX h01 t)
    _ ≤ Real.exp (-t * ((1 + δ) * m)) * Real.exp (m * (Real.exp t - 1)) := by
        gcongr; exact h_indep.mgf_sum_le_exp_mul_exp_sub_one hX h01 t
    _ = Real.exp (-m * bennettRate δ) := by
        rw [← Real.exp_add]; congr 1; dsimp only [t]; rw [Real.exp_log h1d, bennettRate_def]; ring

/-- **Upper-tail rational multiplicative Chernoff bound**: for mutually independent `[0, 1]`
variables `(X i)_{i ∈ s}` and every `δ ≥ 0`,
`μ.real {ω | (1 + δ) * (∑ i ∈ s, μ[X i]) ≤ ∑ i ∈ s, X i ω} ≤
  exp (-(∑ i ∈ s, μ[X i]) * δ ^ 2 / (2 + 2 * δ / 3))`. -/
theorem measureReal_sum_ge_one_add_mul_le_exp (h_indep : iIndepFun X μ)
    {s : Finset ι} {δ : ℝ} (hX : ∀ i ∈ s, AEMeasurable (X i) μ)
    (h01 : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0 : ℝ) 1) (hδ : 0 ≤ δ) :
    μ.real {ω | (1 + δ) * (∑ i ∈ s, μ[X i]) ≤ ∑ i ∈ s, X i ω} ≤
      Real.exp (-(∑ i ∈ s, μ[X i]) * δ ^ 2 / (2 + 2 * δ / 3)) := by
  refine (h_indep.measureReal_sum_ge_one_add_mul_le_exp_bennettRate hX h01 hδ).trans ?_
  set m : ℝ := ∑ i ∈ s, μ[X i]
  have hm : 0 ≤ m := sum_integral_nonneg_of_ae_mem_Icc h01
  have hrate := mul_le_mul_of_nonneg_left (bernstein_rate_le_bennettRate hδ) hm
  have halg : m * (δ ^ 2 / (2 * (1 + δ / 3))) = m * δ ^ 2 / (2 + 2 * δ / 3) := by
    have hden1 : (2 * (1 + δ / 3) : ℝ) ≠ 0 := by positivity
    have hden2 : (2 + 2 * δ / 3 : ℝ) ≠ 0 := by positivity
    field_simp [hden1, hden2]
  rw [halg] at hrate
  refine Real.exp_le_exp.mpr ?_
  have hneg : -(m * δ ^ 2 / (2 + 2 * δ / 3)) = -m * δ ^ 2 / (2 + 2 * δ / 3) := by ring
  linarith

/-- **Upper-tail `δ ^ 2 / 3` multiplicative Chernoff bound**: for mutually independent `[0, 1]`
variables `(X i)_{i ∈ s}` and every `δ ∈ [0, 1]`,
`μ.real {ω | (1 + δ) * (∑ i ∈ s, μ[X i]) ≤ ∑ i ∈ s, X i ω} ≤
  exp (-(∑ i ∈ s, μ[X i]) * δ ^ 2 / 3)`. -/
theorem measureReal_sum_ge_one_add_mul_le_exp_div_three (h_indep : iIndepFun X μ)
    {s : Finset ι} {δ : ℝ} (hX : ∀ i ∈ s, AEMeasurable (X i) μ)
    (h01 : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0 : ℝ) 1) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    μ.real {ω | (1 + δ) * (∑ i ∈ s, μ[X i]) ≤ ∑ i ∈ s, X i ω} ≤
      Real.exp (-(∑ i ∈ s, μ[X i]) * δ ^ 2 / 3) := by
  refine (h_indep.measureReal_sum_ge_one_add_mul_le_exp hX h01 hδ0).trans ?_
  set m : ℝ := ∑ i ∈ s, μ[X i]
  have hm : 0 ≤ m := sum_integral_nonneg_of_ae_mem_Icc h01
  have hdiv : m * δ ^ 2 / 3 ≤ m * δ ^ 2 / (2 + 2 * δ / 3) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  refine Real.exp_le_exp.mpr ?_
  have h1 : -(m * δ ^ 2 / (2 + 2 * δ / 3)) = -m * δ ^ 2 / (2 + 2 * δ / 3) := by ring
  have h2 : -(m * δ ^ 2 / 3) = -m * δ ^ 2 / 3 := by ring
  linarith

/-- **Lower-tail Bennett-rate multiplicative Chernoff bound**: for mutually independent `[0, 1]`
variables `(X i)_{i ∈ s}` and every `δ ∈ [0, 1)`,
`μ.real {ω | ∑ i ∈ s, X i ω ≤ (1 - δ) * (∑ i ∈ s, μ[X i])} ≤
  exp (-(∑ i ∈ s, μ[X i]) * bennettRate (-δ))`. -/
theorem measureReal_sum_le_one_sub_mul_le_exp_bennettRate (h_indep : iIndepFun X μ)
    {s : Finset ι} {δ : ℝ} (hX : ∀ i ∈ s, AEMeasurable (X i) μ)
    (h01 : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0 : ℝ) 1) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    μ.real {ω | ∑ i ∈ s, X i ω ≤ (1 - δ) * (∑ i ∈ s, μ[X i])} ≤
      Real.exp (-(∑ i ∈ s, μ[X i]) * bennettRate (-δ)) := by
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  set m : ℝ := ∑ i ∈ s, μ[X i]
  have h1d : 0 < 1 - δ := sub_pos.mpr hδ1
  set t : ℝ := Real.log (1 - δ)
  have ht : t ≤ 0 := Real.log_nonpos h1d.le (by linarith)
  calc
    μ.real {ω | ∑ i ∈ s, X i ω ≤ (1 - δ) * m}
      ≤ Real.exp (-t * ((1 - δ) * m)) * mgf (fun ω ↦ ∑ i ∈ s, X i ω) μ t :=
        measure_le_le_exp_mul_mgf ((1 - δ) * m) ht
          (h_indep.integrable_exp_mul_sum_of_ae_mem_Icc hX h01 t)
    _ ≤ Real.exp (-t * ((1 - δ) * m)) * Real.exp (m * (Real.exp t - 1)) := by
        gcongr; exact h_indep.mgf_sum_le_exp_mul_exp_sub_one hX h01 t
    _ = Real.exp (-m * bennettRate (-δ)) := by
        rw [← Real.exp_add]; congr 1; dsimp only [t]
        have harg : 1 + -δ = 1 - δ := (sub_eq_add_neg 1 δ).symm
        rw [Real.exp_log h1d, bennettRate_def (-δ), harg]; ring

end iIndepFun

section BernoulliAndBinomial

/-- On `ι → ℕ` equipped with `Measure.pi fun _ ↦ Ber((1 : ℕ), 0, p)`, the coordinate evaluations
`(i, ω) ↦ ω i` are mutually independent. -/
theorem iIndepFun_eval_pi_bernoulliMeasure (ι : Type*) [Fintype ι] (p : unitInterval) :
    iIndepFun (fun (i : ι) (ω : ι → ℕ) ↦ ω i) (Measure.pi fun _ : ι ↦ Ber((1 : ℕ), 0, p)) :=
  iIndepFun_pi fun _ ↦ aemeasurable_id

/-- On `Measure.pi fun _ : ι ↦ Ber((1 : ℕ), 0, p)`, each coordinate `ω ↦ ω i` has law
`Ber((1 : ℕ), 0, p)`. -/
theorem hasLaw_eval_pi_bernoulliMeasure {ι : Type*} [Fintype ι] (p : unitInterval) (i : ι) :
    HasLaw (fun ω : ι → ℕ ↦ ω i) Ber((1 : ℕ), 0, p)
      (Measure.pi fun _ : ι ↦ Ber((1 : ℕ), 0, p)) :=
  (measurePreserving_eval (fun _ : ι ↦ Ber((1 : ℕ), 0, p)) i).hasLaw

/-- On `Measure.pi fun _ : ι ↦ Ber((1 : ℕ), 0, p)`, `ω ↦ ∑ i : ι, ω i` has law
`Bin(Fintype.card ι, p)`. -/
theorem hasLaw_sum_pi_bernoulliMeasure (ι : Type*) [Fintype ι] (p : unitInterval) :
    HasLaw (fun ω : ι → ℕ ↦ ∑ i : ι, ω i) Bin(Fintype.card ι, p)
      (Measure.pi fun _ : ι ↦ Ber((1 : ℕ), 0, p)) :=
  TauCeti.Probability.iIndepFun.hasLaw_sum_bernoulli
    (iIndepFun_eval_pi_bernoulliMeasure ι p) (hasLaw_eval_pi_bernoulliMeasure p)

/-- **Unconditional cumulative mass sum formula for `Bin(n, p)`**: for all `n, b : ℕ` and
`p : unitInterval`, `Bin(n, p).real (Set.Iic b) =
  ∑ k ∈ Finset.range (b + 1), (n.choose k : ℝ) * (p : ℝ) ^ k * (1 - p) ^ (n - k)`. -/
theorem binomial_real_Iic_eq_sum (n b : ℕ) (p : unitInterval) :
    Bin(n, p).real (Set.Iic b) =
      ∑ k ∈ Finset.range (b + 1), (n.choose k : ℝ) * (p : ℝ) ^ k * (1 - p) ^ (n - k) := by
  have hset : (Set.Iic b : Set ℕ) = ⋃ k ∈ Finset.range (b + 1), ({k} : Set ℕ) := by ext k; simp
  have hdisj : (↑(Finset.range (b + 1)) : Set ℕ).PairwiseDisjoint (fun k : ℕ ↦ ({k} : Set ℕ)) :=
    fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr hne
  rw [hset, measureReal_biUnion_finset hdisj (fun k _ ↦ measurableSet_singleton k)]
  simp_rw [binomial_real_singleton]

private noncomputable abbrev bernoulliProd (n : ℕ) (p : unitInterval) : Measure (Fin n → ℕ) :=
  Measure.pi fun _ : Fin n ↦ Ber((1 : ℕ), 0, p)

private lemma iIndepFun_cast_eval_bernoulliProd (n : ℕ) (p : unitInterval) :
    iIndepFun (fun (i : Fin n) (ω : Fin n → ℕ) ↦ (ω i : ℝ)) (bernoulliProd n p) := by
  simpa [Function.comp_def] using
    (iIndepFun_eval_pi_bernoulliMeasure (Fin n) p).comp
      (fun _ ↦ (Nat.cast : ℕ → ℝ)) (fun _ ↦ Measurable.of_discrete)

private lemma aemeasurable_cast_eval_bernoulliProd (n : ℕ) (p : unitInterval) :
    ∀ i ∈ (Finset.univ : Finset (Fin n)),
      AEMeasurable (fun ω : Fin n → ℕ ↦ (ω i : ℝ)) (bernoulliProd n p) :=
  fun i _ ↦
    (TauCeti.Probability.hasLaw_cast_eval_bernoulliMeasure (fun _ : Fin n ↦ p) i).aemeasurable

private lemma ae_mem_Icc_cast_eval_bernoulliProd (n : ℕ) (p : unitInterval) :
    ∀ i ∈ (Finset.univ : Finset (Fin n)),
      ∀ᵐ ω ∂(bernoulliProd n p), (ω i : ℝ) ∈ Set.Icc (0 : ℝ) 1 := fun i _ ↦ by
  have hlaw := TauCeti.Probability.hasLaw_cast_eval_bernoulliMeasure (fun _ : Fin n ↦ p) i
  have hm : Measurable (fun x : ℝ ↦ x ∈ Set.Icc (0 : ℝ) 1) :=
    measurableSet_setOfPred.mp isClosed_Icc.measurableSet
  rw [hlaw.ae_iff hm, ae_iff]
  exact bernoulliMeasure_apply_of_notMem_of_notMem p isClosed_Icc.measurableSet.compl
    (by simp) (by simp)

private lemma sum_integral_cast_eval_bernoulliProd (n : ℕ) (p : unitInterval) :
    (∑ i ∈ (Finset.univ : Finset (Fin n)), ∫ ω, (ω i : ℝ) ∂(bernoulliProd n p)) =
      (p : ℝ) * n := by
  have hcoord : ∀ i : Fin n, ∫ ω, (ω i : ℝ) ∂(bernoulliProd n p) = (p : ℝ) := fun i ↦
    TauCeti.Probability.integral_of_hasLaw_bernoulliMeasure
      (TauCeti.Probability.hasLaw_cast_eval_bernoulliMeasure (fun _ : Fin n ↦ p) i)
  simp [hcoord, mul_comm]

private lemma measureReal_eq_bernoulliProd_of_hasLaw_map_cast_binomial
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {Y : Ω → ℝ}
    {n : ℕ} {p : unitInterval} (hY : HasLaw Y Bin(ℝ, n, p) P)
    {q : ℝ → Prop} (hq : MeasurableSet {y : ℝ | q y}) :
    P.real {ω | q (Y ω)} =
      (bernoulliProd n p).real {ω : Fin n → ℕ | q (∑ i ∈ Finset.univ, (ω i : ℝ))} := by
  have hcast : HasLaw (Nat.cast : ℕ → ℝ) Bin(ℝ, n, p) Bin(n, p) :=
    ⟨Measurable.of_discrete.aemeasurable, rfl⟩
  have hsum_nat : HasLaw (fun ω : Fin n → ℕ ↦ ∑ i : Fin n, ω i) Bin(n, p) (bernoulliProd n p) := by
    simpa [Fintype.card_fin] using hasLaw_sum_pi_bernoulliMeasure (Fin n) p
  have hsum_real : HasLaw (fun ω : Fin n → ℕ ↦ ∑ i ∈ Finset.univ, (ω i : ℝ))
      Bin(ℝ, n, p) (bernoulliProd n p) := by
    simpa [Function.comp_def, Nat.cast_sum] using hcast.comp hsum_nat
  rw [hY.measureReal_eq hq, hsum_real.measureReal_eq hq]

private lemma hasLaw_natCast_of_hasLaw_binomial {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {X : Ω → ℕ} {n : ℕ} {p : unitInterval} (hX : HasLaw X Bin(n, p) P) :
    HasLaw (fun ω ↦ (X ω : ℝ)) Bin(ℝ, n, p) P :=
  (⟨Measurable.of_discrete.aemeasurable, rfl⟩ :
    HasLaw (Nat.cast : ℕ → ℝ) Bin(ℝ, n, p) Bin(n, p)).fun_comp hX

/-- Upper-tail Bennett-rate multiplicative Chernoff bound for `HasLaw Y Bin(ℝ, n, p) P`
(`0 ≤ δ`). -/
theorem measureReal_ge_one_add_mul_le_exp_bennettRate_of_hasLaw_map_cast_binomial
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {Y : Ω → ℝ}
    {n : ℕ} {p : unitInterval} {δ : ℝ} (hY : HasLaw Y Bin(ℝ, n, p) P) (hδ : 0 ≤ δ) :
    P.real {ω | (1 + δ) * ((p : ℝ) * n) ≤ Y ω} ≤
      Real.exp (-((p : ℝ) * n) * bennettRate δ) := by
  rw [measureReal_eq_bernoulliProd_of_hasLaw_map_cast_binomial hY measurableSet_Ici]
  have h :=
    (iIndepFun_cast_eval_bernoulliProd n p).measureReal_sum_ge_one_add_mul_le_exp_bennettRate
      (aemeasurable_cast_eval_bernoulliProd n p) (ae_mem_Icc_cast_eval_bernoulliProd n p) hδ
  rwa [sum_integral_cast_eval_bernoulliProd] at h

/-- Upper-tail `δ ^ 2 / 3` multiplicative Chernoff bound for `HasLaw Y Bin(ℝ, n, p) P`
(`δ ∈ [0, 1]`). -/
theorem measureReal_ge_one_add_mul_le_exp_div_three_of_hasLaw_map_cast_binomial
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {Y : Ω → ℝ}
    {n : ℕ} {p : unitInterval} {δ : ℝ} (hY : HasLaw Y Bin(ℝ, n, p) P)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    P.real {ω | (1 + δ) * ((p : ℝ) * n) ≤ Y ω} ≤
      Real.exp (-((p : ℝ) * n) * δ ^ 2 / 3) := by
  rw [measureReal_eq_bernoulliProd_of_hasLaw_map_cast_binomial hY measurableSet_Ici]
  have h := (iIndepFun_cast_eval_bernoulliProd n p).measureReal_sum_ge_one_add_mul_le_exp_div_three
    (aemeasurable_cast_eval_bernoulliProd n p) (ae_mem_Icc_cast_eval_bernoulliProd n p) hδ0 hδ1
  rwa [sum_integral_cast_eval_bernoulliProd] at h

/-- Lower-tail Bennett-rate multiplicative Chernoff bound for `HasLaw Y Bin(ℝ, n, p) P`
(`δ ∈ [0, 1)`). -/
theorem measureReal_le_one_sub_mul_le_exp_bennettRate_of_hasLaw_map_cast_binomial
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {Y : Ω → ℝ}
    {n : ℕ} {p : unitInterval} {δ : ℝ} (hY : HasLaw Y Bin(ℝ, n, p) P)
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    P.real {ω | Y ω ≤ (1 - δ) * ((p : ℝ) * n)} ≤
      Real.exp (-((p : ℝ) * n) * bennettRate (-δ)) := by
  rw [measureReal_eq_bernoulliProd_of_hasLaw_map_cast_binomial hY measurableSet_Iic]
  have h :=
    (iIndepFun_cast_eval_bernoulliProd n p).measureReal_sum_le_one_sub_mul_le_exp_bennettRate
      (aemeasurable_cast_eval_bernoulliProd n p) (ae_mem_Icc_cast_eval_bernoulliProd n p) hδ0 hδ1
  rwa [sum_integral_cast_eval_bernoulliProd] at h

/-- **Upper-tail Bennett-rate multiplicative Chernoff bound for `HasLaw X Bin(n, p) P`**
(`0 ≤ δ`). -/
theorem measureReal_ge_one_add_mul_le_exp_bennettRate_of_hasLaw_binomial
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : Ω → ℕ}
    {n : ℕ} {p : unitInterval} {δ : ℝ} (hX : HasLaw X Bin(n, p) P) (hδ : 0 ≤ δ) :
    P.real {ω | (1 + δ) * ((p : ℝ) * n) ≤ (X ω : ℝ)} ≤
      Real.exp (-((p : ℝ) * n) * bennettRate δ) :=
  measureReal_ge_one_add_mul_le_exp_bennettRate_of_hasLaw_map_cast_binomial
    (hasLaw_natCast_of_hasLaw_binomial hX) hδ

/-- **Upper-tail `δ ^ 2 / 3` multiplicative Chernoff bound for `HasLaw X Bin(n, p) P`**
(`δ ∈ [0, 1]`). -/
theorem measureReal_ge_one_add_mul_le_exp_div_three_of_hasLaw_binomial
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : Ω → ℕ}
    {n : ℕ} {p : unitInterval} {δ : ℝ} (hX : HasLaw X Bin(n, p) P)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    P.real {ω | (1 + δ) * ((p : ℝ) * n) ≤ (X ω : ℝ)} ≤
      Real.exp (-((p : ℝ) * n) * δ ^ 2 / 3) :=
  measureReal_ge_one_add_mul_le_exp_div_three_of_hasLaw_map_cast_binomial
    (hasLaw_natCast_of_hasLaw_binomial hX) hδ0 hδ1

/-- **Lower-tail Bennett-rate multiplicative Chernoff bound for `HasLaw X Bin(n, p) P`**
(`δ ∈ [0, 1)`). -/
theorem measureReal_le_one_sub_mul_le_exp_bennettRate_of_hasLaw_binomial
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : Ω → ℕ}
    {n : ℕ} {p : unitInterval} {δ : ℝ} (hX : HasLaw X Bin(n, p) P)
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    P.real {ω | (X ω : ℝ) ≤ (1 - δ) * ((p : ℝ) * n)} ≤
      Real.exp (-((p : ℝ) * n) * bennettRate (-δ)) :=
  measureReal_le_one_sub_mul_le_exp_bennettRate_of_hasLaw_map_cast_binomial
    (hasLaw_natCast_of_hasLaw_binomial hX) hδ0 hδ1

/-- Upper-tail Bennett-rate multiplicative Chernoff bound directly on `Bin(n, p)` (`0 ≤ δ`). -/
theorem binomial_real_ge_one_add_mul_le_exp_bennettRate (n : ℕ) (p : unitInterval) {δ : ℝ}
    (hδ : 0 ≤ δ) :
    Bin(n, p).real {k : ℕ | (1 + δ) * ((p : ℝ) * n) ≤ (k : ℝ)} ≤
      Real.exp (-((p : ℝ) * n) * bennettRate δ) :=
  measureReal_ge_one_add_mul_le_exp_bennettRate_of_hasLaw_binomial HasLaw.id hδ

/-- Upper-tail `δ ^ 2 / 3` multiplicative Chernoff bound directly on `Bin(n, p)` (`δ ∈ [0, 1]`). -/
theorem binomial_real_ge_one_add_mul_le_exp_div_three (n : ℕ) (p : unitInterval) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    Bin(n, p).real {k : ℕ | (1 + δ) * ((p : ℝ) * n) ≤ (k : ℝ)} ≤
      Real.exp (-((p : ℝ) * n) * δ ^ 2 / 3) :=
  measureReal_ge_one_add_mul_le_exp_div_three_of_hasLaw_binomial HasLaw.id hδ0 hδ1

/-- Lower-tail Bennett-rate multiplicative Chernoff bound directly on `Bin(n, p)` (`δ ∈ [0, 1)`). -/
theorem binomial_real_le_one_sub_mul_le_exp_bennettRate (n : ℕ) (p : unitInterval) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    Bin(n, p).real {k : ℕ | (k : ℝ) ≤ (1 - δ) * ((p : ℝ) * n)} ≤
      Real.exp (-((p : ℝ) * n) * bennettRate (-δ)) :=
  measureReal_le_one_sub_mul_le_exp_bennettRate_of_hasLaw_binomial HasLaw.id hδ0 hδ1

end BernoulliAndBinomial

end ProbabilityTheory

namespace PaperLib.ProbabilityTheory

open _root_.ProbabilityTheory

end PaperLib.ProbabilityTheory
