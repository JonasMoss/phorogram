module

public import PseudoRegular.RunUpper
public import PseudoRegular.RunBlocks
public import PseudoRegular.Expected
import Mathlib.Tactic

/-! The sample upper bound and the reduction of mean convergence to `RunLower`.
Theorem `runLower` in `StageD` discharges this condition. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular
open GeneralPilot SharpRisk

variable {f g : ℝ → ℝ} {t : ℝ}

/-- **The upper bound**, for a density on the line. -/
theorem runPriced_upper (ht : 0 ≤ t) (hD : Dens f g) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (∫ X, runPricedLoss f t X ∂iidLaw (densLaw f) n) / (n:ℝ)^(1/3:ℝ) ≤
      (∫ x in (0:ℝ)..1, runD f g t x) + ε := by
  obtain ⟨q, h1, hq⟩ := (((mesh_limitU hD ht).eventually_lt_const
    (lt_add_of_pos_right _ hε)).and (eventually_gt_atTop 0)).exists
  filter_upwards [(blockSumU_tendsto ht hD hq hq).eventually_lt_const h1,
    eventually_gt_atTop 0] with n h2 hn
  have hm : 0 < q*q := Nat.mul_pos hq hq
  refine le_trans (div_le_div_of_nonneg_right ?_ (by positivity)) h2.le
  have hI : ∀ J ∈ Finset.range (blocks q n), Integrable
      (fun X => blockU t f X (blocks q n) (q*q) J) (iidLaw (densLaw f) n) := fun J hJ =>
    integrable_blockU ht hD hn hm (Finset.mem_range.mp hJ)
  rw [← integral_finsetSum _ hI]
  exact integral_mono (integrable_runPriced ht hD hn) (integrable_finsetSum _ hI)
    fun X => runPriced_le_blocks ht hD X (blocks_pos hq hn) hm

def RunLower (f : ℝ → ℝ) (t : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, runG f t - ε ≤
    (∫ X, runPricedLoss f t X ∂sampleLaw f n) / scale n

theorem runPriced_upper_sample (h : H1Density f) (ht : 0 ≤ t) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (∫ X, runPricedLoss f t X ∂sampleLaw f n) / scale n ≤ runG f t + ε := by
  have hh := runPriced_upper ht h.dens hε
  simp only [h.law_ext,runPricedLoss_ext,runG_ext] at hh
  exact hh

theorem runPriced_mean (h : H1Density f) (ht : 0 ≤ t) (hl : RunLower f t) :
    Tendsto (fun n : ℕ => (∫ X, runPricedLoss f t X ∂sampleLaw f n) / scale n) atTop
      (𝓝 (runG f t)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [runPriced_upper_sample h ht (half_pos hε), hl _ (half_pos hε)] with n h1 h2
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end OracleCount.PseudoRegular
