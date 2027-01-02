module

public import PseudoRegular.CodeControl
public import AlmostSure.Sequence
import Mathlib.Tactic

/-! The oracle may choose its run boundaries and all subdivision counts
after seeing the sample. No minimum width is imposed on its bins. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular
open GeneralPilot

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {f : ℝ → ℝ} {K : ℕ → ℕ} {Z : ∀ n : ℕ, Ω → Fin n → ℝ}

theorem summableTests (h : H1Density f) (hk : Subcritical K) : SummableTests f K :=
  summableTests_of_codeTails h hk (codeTails h K)

/-- The cap can oscillate. Only the iid marginal law at each n is needed. -/
theorem subcritical_oracle (h : H1Density f) (hk : Subcritical K)
    (hz : ∀ n, HasLaw (Z n) (sampleLaw f n) μ) :
    (∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * runLoss f (Z n ω) (K n) -
      fixedC f (K n)) atTop (𝓝 0)) ∧
    Tendsto (fun n : ℕ => ∫ X, |(n:ℝ)^(2/3:ℝ) * runLoss f X (K n) - fixedC f (K n)|
      ∂sampleLaw f n) atTop (𝓝 0) :=
  subcritical_of_tails h hk hz (summableTests h hk)

open AlmostSure in
theorem subcritical_iid (h : H1Density f) (hk : Subcritical K) :
    (∀ᵐ ω ∂seqLaw f, Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * runLoss f (first n ω) (K n) -
      fixedC f (K n)) atTop (𝓝 0)) ∧
    Tendsto (fun n : ℕ => ∫ X, |(n:ℝ)^(2/3:ℝ) * runLoss f X (K n) - fixedC f (K n)|
      ∂sampleLaw f n) atTop (𝓝 0) := by
  have : IsProbabilityMeasure (densLaw f) := by rw [← h.law_ext]; exact h.dens.prob
  exact subcritical_oracle (μ := seqLaw f) (Z := first) h hk
    (fun n => ⟨(measurable_first n).aemeasurable,first_law (densLaw f) n⟩)

theorem subcritical_limit (h : H1Density f) (hk : Subcritical K)
    (hz : ∀ n, HasLaw (Z n) (sampleLaw f n) μ) {C : ℝ}
    (hc : Tendsto (fun n => fixedC f (K n)) atTop (𝓝 C)) :
    (∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * runLoss f (Z n ω) (K n))
      atTop (𝓝 C)) ∧
    Tendsto (fun n : ℕ => ∫ X, |(n:ℝ)^(2/3:ℝ) * runLoss f X (K n) - C|
      ∂sampleLaw f n) atTop (𝓝 0) := by
  obtain ⟨has,hl⟩ := subcritical_oracle h hk hz
  constructor
  · filter_upwards [has] with ω hw
    simpa only [sub_add_cancel,zero_add] using hw.add hc
  · have hh := hl.add (hc.sub_const C).abs
    rw [sub_self,abs_zero,add_zero] at hh
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds hh (Eventually.of_forall fun n => integral_nonneg fun _ => abs_nonneg _) ?_
    filter_upwards [eventually_gt_atTop 0,hk.1] with n hn hp
    have := h.prob
    have hi := (runLoss_int h hn hp).const_mul ((n:ℝ)^(2/3:ℝ))
    have hd := (hi.sub (integrable_const (fixedC f (K n)))).abs
    have he := integrable_const (μ := sampleLaw f n) |fixedC f (K n) - C|
    refine (integral_mono (hi.sub (integrable_const C)).abs (hd.add he) ?_).trans_eq ?_
    · intro X
      exact abs_sub_le _ (fixedC f (K n)) _
    · rw [integral_add' hd he,integral_const,probReal_univ,one_smul]
      rfl

theorem fixed_cap_oracle (h : H1Density f) {k : ℕ} (hk : 0 < k)
    (hz : ∀ n, HasLaw (Z n) (sampleLaw f n) μ) :
    (∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * runLoss f (Z n ω) k)
      atTop (𝓝 (fixedC f k))) ∧
    Tendsto (fun n : ℕ => ∫ X, |(n:ℝ)^(2/3:ℝ) * runLoss f X k - fixedC f k|
      ∂sampleLaw f n) atTop (𝓝 0) :=
  subcritical_limit (K := fun _ => k) h
    ⟨Eventually.of_forall fun _ => hk,tendsto_const_nhds.div_atTop scale_limit⟩ hz tendsto_const_nhds

/-- Every diverging subcritical sequence attains the same explicit integral. -/
theorem growing_cap_oracle (h : H1Density f) (hk : Subcritical K) (hg : Tendsto K atTop atTop)
    (hz : ∀ n, HasLaw (Z n) (sampleLaw f n) μ) :
    let C := regularK * ∫ x in (0:ℝ)..1, (f x * |deriv f x|)^(2/3:ℝ)
    (∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * runLoss f (Z n ω) (K n))
      atTop (𝓝 C)) ∧
    Tendsto (fun n : ℕ => ∫ X, |(n:ℝ)^(2/3:ℝ) * runLoss f X (K n) - C|
      ∂sampleLaw f n) atTop (𝓝 0) :=
  subcritical_limit h hk hz ((fixedC_tendsto h).comp hg)

end OracleCount.PseudoRegular
