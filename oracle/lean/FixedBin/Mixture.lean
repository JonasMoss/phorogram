module

public import FixedBin.Basic
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Tactic

/-! # From two local probability bounds to the joint mixture

See oracle/note/fixed-bin/README.md, “Different orders at the winning cut”, (3).
Only continuity at the two limit points is needed to compare the test integrals.
The sample spaces may depend on the sample size. -/

open MeasureTheory ProbabilityTheory BoundedContinuousFunction Set Filter Topology
noncomputable section
@[expose] public section
namespace OracleCount.FixedBin

variable {Y₀ : Type} [MetricSpace Y₀] [SecondCountableTopology Y₀]
  [MeasurableSpace Y₀] [BorelSpace Y₀]

private lemma test_error {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X Y : Ω → Y₀} (hx : Measurable X) (hy : Measurable Y)
    (g : Y₀ →ᵇ ℝ) {δ η : ℝ} (he : 0 < η)
    (h : ∀ ω, dist (X ω) (Y ω) < δ → ‖g (X ω) - g (Y ω)‖ < η) :
    dist (∫ ω, g (X ω) ∂μ) (∫ ω, g (Y ω) ∂μ) ≤
      η + μ.real {ω | δ ≤ dist (X ω) (Y ω)} * (2 * ‖g‖ + 1) := by
  let E := {ω | δ ≤ dist (X ω) (Y ω)}
  have hE : MeasurableSet E := measurableSet_le measurable_const (hx.dist hy)
  have hi {V : Ω → Y₀} (hv : Measurable V) :
      Integrable (fun ω => g (V ω)) μ :=
    Integrable.of_bound (g.continuous.measurable.comp hv).aestronglyMeasurable ‖g‖
      (ae_of_all _ fun ω => g.norm_coe_le_norm (V ω))
  rw [dist_eq_norm, ← integral_sub (hi hx) (hi hy)]
  have h₀ := integrable_const (μ := μ) η
  have h₁ := (integrable_const (μ := μ) (2 * ‖g‖ + 1)).indicator hE
  refine le_trans (norm_integral_le_of_norm_le (h₀.add h₁) ?_) ?_
  · filter_upwards with ω
    rw [Pi.add_apply]
    by_cases hω : ω ∈ E
    · rw [indicator_of_mem hω]
      refine (norm_sub_le _ _).trans ?_
      linarith [g.norm_coe_le_norm (X ω), g.norm_coe_le_norm (Y ω)]
    · rw [indicator_of_notMem hω, add_zero]
      exact (h ω (lt_of_not_ge hω)).le
  · rw [integral_add' h₀ h₁, integral_const, probReal_univ, one_smul,
      integral_indicator_const _ hE, smul_eq_mul]

variable {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)]
  (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
  (S : ∀ n, Ω n → ℝ) (Z : ∀ n, Ω n → Y₀) (R : ℝ → Y₀)
  (hs : ∀ n, Measurable (S n)) (hz : ∀ n, Measurable (Z n))
  (hc : ∀ n ω, S n ω = first ∨ S n ω = second)
  (hw : Tendsto (fun n => (μ n).real {ω | S n ω = first}) atTop (𝓝 (1/2)))
  (hb : ∀ δ > (0:ℝ), ∀ ε > (0:ℝ), ∀ᶠ n in atTop,
    (μ n).real {ω | δ ≤ dist (Z n ω) (R (S n ω))} ≤ ε)

include hs hz hc hw hb

/-- A two-point mixture from a random center and an approximation in probability.
There is no independence hypothesis. -/
theorem mixture (g : Y₀ →ᵇ ℝ) :
    Tendsto (fun n => ∫ ω, g (Z n ω) ∂μ n) atTop (𝓝 ((g (R first) + g (R second))/2)) := by
  let E := fun n => {ω | S n ω = first}
  have hE (n : ℕ) : MeasurableSet (E n) := measurableSet_eq_fun (hs n) measurable_const
  have hR (n : ℕ) : Measurable fun ω => R (S n ω) := by
    have heq : (fun ω => R (S n ω)) =
        fun ω => if S n ω = first then R first else R second := by
      funext ω
      by_cases hω : S n ω = first
      · simp [hω]
      · rw [ite_eq_right hω, (hc n ω).resolve_left hω]
    rw [heq]
    exact Measurable.ite (hE n) measurable_const measurable_const
  have hlim : Tendsto (fun n => ∫ ω, g (R (S n ω)) ∂μ n)
      atTop (𝓝 ((g (R first) + g (R second))/2)) := by
    have h := (hw.mul_const (g (R first) - g (R second))).add_const (g (R second))
    rw [show (1:ℝ)/2 * (g (R first) - g (R second)) + g (R second) =
      (g (R first) + g (R second))/2 by ring] at h
    refine h.congr' (Eventually.of_forall fun n => ?_)
    have heq : (fun ω => g (R (S n ω))) =
        fun ω => (E n).indicator (fun _ => g (R first) - g (R second)) ω + g (R second) := by
      funext ω
      by_cases hω : ω ∈ E n
      · rw [indicator_of_mem hω, show S n ω = first from hω, sub_add_cancel]
      · rw [indicator_of_notMem hω, (hc n ω).resolve_left hω, zero_add]
    dsimp only
    rw [heq, integral_add ((integrable_const _).indicator (hE n)) (integrable_const _),
      integral_indicator_const _ (hE n), integral_const, smul_eq_mul, probReal_univ, one_smul]
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hp : 0 < ε/3 := by positivity
  obtain ⟨d₁,h₁,hf⟩ := Metric.continuousAt_iff.mp (g.continuous.continuousAt
    (x := R first)) (ε/3) hp
  obtain ⟨d₂,h₂,hs'⟩ := Metric.continuousAt_iff.mp (g.continuous.continuousAt
    (x := R second)) (ε/3) hp
  have hcst : 0 < 2 * ‖g‖ + 1 := by positivity
  filter_upwards [hb (min d₁ d₂) (lt_min h₁ h₂) ((ε/3) / (2 * ‖g‖ + 1)) (by positivity),
    Metric.tendsto_nhds.mp hlim _ hp] with n hn ht
  have hclose (ω : Ω n) (hd : dist (Z n ω) (R (S n ω)) < min d₁ d₂) :
      ‖g (Z n ω) - g (R (S n ω))‖ < ε/3 := by
    rw [← dist_eq_norm]
    rcases hc n ω with hω|hω
    · rw [hω] at hd ⊢
      exact hf (lt_min_iff.mp hd).1
    · rw [hω] at hd ⊢
      exact hs' (lt_min_iff.mp hd).2
  have hbound := test_error (μ := μ n) (hz n) (hR n) g hp hclose
  refine (dist_triangle _ (∫ ω, g (R (S n ω)) ∂μ n) _).trans_lt ?_
  linarith only [hbound, ht, (le_div_iff₀ hcst).mp hn]

/-- The limit law puts half the mass at each reported pair. -/
theorem mixture_dist :
    TendstoInDistribution Z atTop (fun b : Bool => if b then R first else R second)
      μ (bernoulliMeasure true false ⟨1/2, by norm_num⟩) := by
  refine (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    (fun n => (hz n).aemeasurable) (measurable_of_countable _).aemeasurable).mpr ?_
  intro g
  rw [integral_bernoulliMeasure]
  simp only [smul_eq_mul, ↓reduceIte, Bool.false_eq_true]
  convert mixture μ S Z R hs hz hc hw hb g using 2
  ring

end OracleCount.FixedBin
