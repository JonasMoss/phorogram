module

public import SharpRisk.LowerBound
public import SharpRisk.Positive

/-! # The sharp oracle risk of histograms on [0,1]

For every density f in H¹[0,1] the expected loss of the best histogram for f, at the same sample
and over all finite partitions with real knots, satisfies
n^{2/3} E min ‖H - f‖² → C ∫ (f |f'|)^{2/3}, with one constant C > 0 for all f. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.SharpRisk
open GeneralPilot

/-- The upper and lower bounds together. -/
theorem oracle_tendsto {f : ℝ → ℝ} (h : H1Density f) :
    Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, oracleLoss f X ∂sampleLaw f n) atTop
      (𝓝 (sharpC * ∫ x in (0:ℝ)..1, (f x * |deriv f x|)^(2/3:ℝ))) := by
  rw [Metric.tendsto_atTop']
  intro ε hε
  obtain ⟨N, hN⟩ :=
    ((oracle_upper h (half_pos hε)).and (oracle_lower h (half_pos hε))).exists_forall_of_atTop
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨h1, h2⟩ := hN n hn.le
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- The constant is positive, because the risk of one density is of order n^{-2/3}. -/
theorem sharpC_pos : 0 < sharpC := by
  obtain ⟨c, hc, h⟩ := linear_lower
  have h1 := le_of_tendsto_of_tendsto tendsto_const_nhds (oracle_tendsto density_h1) h
  refine sharpC_nonneg.lt_of_ne fun h0 => ?_
  rw [← h0, zero_mul] at h1
  exact hc.not_ge h1

/-- **Sharp oracle risk.** -/
theorem sharp_oracle_risk : ∃ C : ℝ, 0 < C ∧ ∀ f : ℝ → ℝ, H1Density f →
    Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, oracleLoss f X ∂sampleLaw f n) atTop
      (𝓝 (C * ∫ x in (0:ℝ)..1, (f x * |deriv f x|)^(2/3:ℝ))) :=
  ⟨sharpC, sharpC_pos, fun _ h => oracle_tendsto h⟩

end OracleCount.SharpRisk
