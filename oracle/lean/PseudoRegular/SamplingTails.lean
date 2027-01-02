module

public import PseudoRegular.OracleLimit
import Mathlib.Tactic

/-! Countable reduction of the remaining probability estimate. Use outer
probabilities so that no measurability of an arbitrary real-knot search is assumed. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular
open GeneralPilot

def SummableTests (f : ℝ → ℝ) (K : ℕ → ℕ) : Prop :=
  ∀ j : ℕ, ∑' n : ℕ, sampleLaw f n {X | ¬ SamplingTest f X (K n)
    (1/((j:ℝ)+1)) (1/((j:ℝ)+1))} ≠ ⊤

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {f : ℝ → ℝ} {K : ℕ → ℕ} {Z : ∀ n : ℕ, Ω → Fin n → ℝ}

omit [IsProbabilityMeasure μ] in
theorem sampling_ae (hz : ∀ n, HasLaw (Z n) (sampleLaw f n) μ) (hs : SummableTests f K) :
    ∀ᵐ ω ∂μ, Sampling f K (fun n => Z n ω) := by
  let δ := fun j : ℕ => 1/((j:ℝ)+1)
  let bad := fun (j n : ℕ) => {X : Fin n → ℝ | ¬ SamplingTest f X (K n) (δ j) (δ j)}
  have h1 (j : ℕ) : ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, ω ∉ Z n ⁻¹' bad j n := by
    apply ae_eventually_notMem
    refine ne_top_of_le_ne_top (hs j) (tsum_le_tsum fun n => ?_)
    exact (Measure.le_map_apply (hz n).aemeasurable (bad j n)).trans_eq
      (congrArg (fun ν : Measure (Fin n → ℝ) => ν (bad j n)) (hz n).map_eq)
  filter_upwards [ae_all_iff.mpr h1] with ω hω
  intro a ε ha hε
  obtain ⟨j,hj⟩ := (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const
    (lt_min ha hε)).exists
  filter_upwards [hω j] with n hn
  have hg : SamplingTest f (Z n ω) (K n) (δ j) (δ j) := not_not.mp hn
  intro R hr hk d m hd hm
  exact (hg R hr hk d m (fun e he => (hj.le.trans (min_le_left _ _)).trans (hd e he)) hm).trans
    (hj.le.trans (min_le_right _ _))

theorem subcritical_of_tails (h : H1Density f) (hk : Subcritical K)
    (hz : ∀ n, HasLaw (Z n) (sampleLaw f n) μ) (hs : SummableTests f K) :
    (∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * runLoss f (Z n ω) (K n) -
      fixedC f (K n)) atTop (𝓝 0)) ∧
    Tendsto (fun n : ℕ => ∫ X, |(n:ℝ)^(2/3:ℝ) * runLoss f X (K n) - fixedC f (K n)|
      ∂sampleLaw f n) atTop (𝓝 0) :=
  oracle_of_sampling h hk hz (sampling_ae hz hs)

end OracleCount.PseudoRegular
