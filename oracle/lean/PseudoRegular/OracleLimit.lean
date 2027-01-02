module

public import PseudoRegular.Subcritical
import Mathlib.Tactic

/-! From a pathwise sampling bound to almost sure and L¹ convergence.
Only the negative part of the centered loss needs domination. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular
open GeneralPilot

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {f : ℝ → ℝ} {K : ℕ → ℕ} {Z : ∀ n : ℕ, Ω → Fin n → ℝ}

/-- The negative part is bounded for every cap. The deterministic upper
bound then upgrades almost sure tracking to L¹. -/
theorem tracking_l1_of_ae (h : H1Density f) (hk : ∀ᶠ n in atTop, 0 < K n)
    (hz : ∀ n, HasLaw (Z n) (sampleLaw f n) μ)
    (hae : ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * runLoss f (Z n ω) (K n) -
      fixedC f (K n)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => ∫ X, |(n:ℝ)^(2/3:ℝ) * runLoss f X (K n) - fixedC f (K n)|
      ∂sampleLaw f n) atTop (𝓝 0) := by
  let D := fun (n : ℕ) (X : Fin n → ℝ) =>
    (n:ℝ)^(2/3:ℝ) * runLoss f X (K n) - fixedC f (K n)
  change ∀ᵐ ω ∂μ, Tendsto (fun n => D n (Z n ω)) atTop (𝓝 0) at hae
  have hi : ∀ᶠ n in atTop, Integrable (D n) (sampleLaw f n) := by
    filter_upwards [eventually_gt_atTop 0,hk] with n hn hp
    have := h.prob
    exact ((runLoss_int h hn hp).const_mul _).sub (integrable_const _)
  let F := fun (n : ℕ) (X : Fin n → ℝ) => |D n X| - D n X
  have hF : Tendsto (fun n => ∫ X, F n X ∂sampleLaw f n) atTop (𝓝 0) := by
    have hc : Tendsto (fun n => ∫ ω, F n (Z n ω) ∂μ) atTop
        (𝓝 (∫ _ : Ω, (0:ℝ) ∂μ)) := by
      refine tendsto_integral_filter_of_dominated_convergence
        (fun _ => 2 * |fixedC f 1|) ?_ ?_ (integrable_const _) ?_
      · filter_upwards [hi] with n hn
        exact ((hz n).integrable_comp (hn.abs.sub hn)).aestronglyMeasurable
      · filter_upwards [hk] with n hn
        refine ae_of_all _ fun ω => ?_
        have hle : -|fixedC f 1| ≤ D n (Z n ω) := by
          have h1 := (fixedC_anti h one_pos hn).trans (le_abs_self _)
          unfold D
          linarith [mul_nonneg (by positivity : 0 ≤ (n:ℝ)^(2/3:ℝ)) (runLoss_nonneg f (Z n ω) (K n))]
        rw [Real.norm_of_nonneg (show 0 ≤ F n (Z n ω) from sub_nonneg.mpr (le_abs_self _))]
        unfold F
        rcases le_total 0 (D n (Z n ω)) with hp|hp
        · rw [abs_of_nonneg hp]; linarith [abs_nonneg (fixedC f 1)]
        · rw [abs_of_nonpos hp]; linarith
      · filter_upwards [hae] with ω hw
        simpa only [abs_zero,sub_zero] using hw.abs.sub hw
    rw [integral_zero] at hc
    exact hc.congr' (hi.mono fun n hn => (hz n).integral_comp (hn.abs.sub hn).aestronglyMeasurable)
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [eventually_gt_atTop 0,hi,hk,oracle_upper h (half_pos hε),hF.eventually_lt_const (half_pos hε)]
    with n hn0 hn hp hu hl
  have := h.prob
  have he : (∫ X, D n X ∂sampleLaw f n) < ε/2 := by
    have hn' : Integrable (fun X => (n:ℝ)^(2/3:ℝ) * runLoss f X (K n)) (sampleLaw f n) := by
      exact (runLoss_int h hn0 hp).const_mul _
    unfold D
    rw [integral_sub hn' (integrable_const _),integral_const_mul,
      integral_const,probReal_univ,one_smul]
    linarith [hu _ hp]
  change (∫ X, |D n X| - D n X ∂sampleLaw f n) < ε/2 at hl
  rw [integral_sub hn.abs hn] at hl
  change dist (∫ X, |D n X| ∂sampleLaw f n) 0 < ε
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)]
  linarith only [he,hl]

/-- The sampling hypothesis is an explicit input. No independence across sample sizes
is required. The marginal laws suffice for the expectation comparison. -/
theorem oracle_of_sampling (h : H1Density f) (hk : Subcritical K)
    (hz : ∀ n, HasLaw (Z n) (sampleLaw f n) μ)
    (hs : ∀ᵐ ω ∂μ, Sampling f K (fun n => Z n ω)) :
    (∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * runLoss f (Z n ω) (K n) -
      fixedC f (K n)) atTop (𝓝 0)) ∧
    Tendsto (fun n : ℕ => ∫ X, |(n:ℝ)^(2/3:ℝ) * runLoss f X (K n) - fixedC f (K n)|
      ∂sampleLaw f n) atTop (𝓝 0) := by
  have hae := hs.mono fun _ hw => subcritical_of_sampling h hk hw
  exact ⟨hae,tracking_l1_of_ae h hk.1 hz hae⟩

end OracleCount.PseudoRegular
