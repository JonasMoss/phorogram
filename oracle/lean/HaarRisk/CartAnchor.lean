module
public import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic

/-! Fixed-length randomized lower bound in cart-anchor.md.
The path comparison outside a bad set, the probability of that set
and the sampling assumptions are inputs. -/

noncomputable section
@[expose] public section
namespace OracleCount.Cart.Anchor

open MeasureTheory ProbabilityTheory
variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Pay the full cap on the exceptional event. -/
theorem mean {X Z : Ω → ℝ} {bad : Set Ω} (hm : MeasurableSet bad)
    (hx : Integrable X μ) (hz : Integrable Z μ)
    (hle : ∀ ω, ω ∉ bad → X ω ≤ Z ω) (hcap : ∀ ω, X ω ≤ Z ω + 8)
    (hp : μ.real bad ≤ 0.000006) (hnull : ∫ ω, Z ω ∂μ ≤ 3.08) :
    ∫ ω, X ω ∂μ ≤ 3.081 := by
  have hi : Integrable (bad.indicator (fun _ : Ω => (8:ℝ))) μ :=
    (integrable_const _).indicator hm
  have h := integral_mono hx (hz.add hi) (by
    intro ω
    rw [Pi.add_apply]
    by_cases hw : ω ∈ bad
    · simpa [hw] using hcap ω
    · simpa [hw] using hle ω hw)
  simp only [Pi.add_apply] at h
  rw [integral_add hz hi, integral_indicator hm, setIntegral_const, smul_eq_mul] at h
  linarith

def factor (x : ℝ) := 1 + 0.03*(x-3.081)

theorem factor_bounds {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 8) :
    0 ≤ factor x ∧ factor x ≤ 2 := by
  unfold factor
  constructor <;> linarith

theorem factor_mean {X : Ω → ℝ} (hi : Integrable X μ)
    (h : ∫ ω, X ω ∂μ ≤ 3.081) : ∫ ω, factor (X ω) ∂μ ≤ 1 := by
  unfold factor
  have ht : Integrable (fun ω => 0.03*(X ω - 3.081)) μ :=
    (hi.sub (integrable_const _)).const_mul _
  rw [integral_add (integrable_const 1) ht, integral_const_mul, integral_sub hi (integrable_const 3.081)]
  simp only [integral_const, probReal_univ, one_smul]
  linarith

/-- Markov bound before choosing the positive decision threshold. -/
theorem product_bound [Fintype ι] {X : ι → Ω → ℝ} (limit : ℝ)
    (hind : iIndepFun X μ) (hm : ∀ i, Measurable (X i))
    (hb : ∀ i ω, 0 ≤ X i ω ∧ X i ω ≤ 8)
    (hnull : ∀ i, ∫ ω, X i ω ∂μ ≤ 3.081) :
    limit * μ.real {ω | limit ≤ ∏ i, factor (X i ω)} ≤ 1 := by
  have hf : Measurable factor := by unfold factor; fun_prop
  have hpos (i : ι) (ω : Ω) := factor_bounds (hb i ω).1 (hb i ω).2
  have hi (i : ι) : Integrable (X i) μ := by
    refine Integrable.of_bound (hm i).aestronglyMeasurable 8 (ae_of_all μ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hb i ω).1]
    exact (hb i ω).2
  let F := fun ω => ∏ i, factor (X i ω)
  have hF (ω) : 0 ≤ F ω := Finset.prod_nonneg fun i _ => (hpos i ω).1
  have hI : Integrable F μ := by
    have hmeas : Measurable F := by
      unfold F
      exact Finset.measurable_fun_prod _ (fun i _ => hf.comp (hm i))
    refine Integrable.of_bound hmeas.aestronglyMeasurable (∏ _i : ι, (2:ℝ))
      (ae_of_all μ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hF ω)]
    exact Finset.prod_le_prod₀ (fun i _ => (hpos i ω).1) (fun i _ => (hpos i ω).2)
  have hp : ∫ ω, F ω ∂μ ≤ 1 := by
    unfold F
    rw [hind.integral_fun_prod_comp (f := fun _ => factor)
      (fun i => (hm i).aemeasurable) (fun _ => hf.aestronglyMeasurable)]
    exact Finset.prod_le_one₀ (fun i _ => integral_nonneg fun ω => (hpos i ω).1)
      (fun i _ => factor_mean (hi i) (hnull i))
  exact (mul_meas_ge_le_integral_of_nonneg (ae_of_all μ hF) hI limit).trans hp

/-- For any fixed finite collection of independent trials, the null
probability of crossing the specified product threshold is at most 10⁻⁴. -/
theorem false_positive [Fintype ι] {X : ι → Ω → ℝ}
    (hind : iIndepFun X μ) (hm : ∀ i, Measurable (X i))
    (hb : ∀ i ω, 0 ≤ X i ω ∧ X i ω ≤ 8)
    (hnull : ∀ i, ∫ ω, X i ω ∂μ ≤ 3.081) :
    μ.real {ω | 10000 ≤ ∏ i, factor (X i ω)} ≤ 0.0001 := by
  linarith [product_bound 10000 hind hm hb hnull]

/-- Integer factors in the recorded test, after clearing denominators. -/
theorem integer_factor (s : ℝ) :
    1000000 * factor (s/10000) = 1000000 + 3*(s-30810) := by
  unfold factor
  ring

end OracleCount.Cart.Anchor
