module

public import PseudoRegular.Expected
import Mathlib.Tactic

/-! Uniform convergence over every positive deterministic run budget.
The infimum here is outside the expectation. -/
open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular
open GeneralPilot

variable {f : ℝ → ℝ} {n k : ℕ} {B : Bins}

theorem deterministic_le (f : ℝ → ℝ) (n : ℕ) (hb : FreePartition B) (hk : runs B ≤ k) :
    deterministic f n k ≤ expected f n B := by
  refine ciInf_le (f := fun D : {D : Bins // FreePartition D ∧ runs D ≤ k} =>
    expected f n D) ⟨0,forall_mem_range.mpr fun D => ?_⟩ ⟨B,hb,hk⟩
  exact integral_nonneg fun X => histLoss_nonneg f X _

theorem deterministic_uniform (h : H1Density f) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, 0 < k →
      |(n:ℝ)^(2/3:ℝ) * deterministic f n k - fixedC f k| < ε := by
  obtain ⟨C,hc⟩ := correction_bound h
  have ht : Tendsto (fun n => C / scale n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop scale_limit
  filter_upwards [scale_limit.eventually (surrogate_lower h (show 0 < ε/3 by positivity)),
    scale_limit.eventually (recover_all h hε),eventually_gt_atTop 0,
    ht.eventually_lt_const (show 0 < ε/3 by positivity)] with n hl hu hn he k hk
  have ht' := scale_pos hn
  rw [← scale_sq,abs_lt]
  constructor
  · have := feasible hk
    have hb : fixedC f k - 2*(ε/3) ≤ scale n^2 * deterministic f n k := by
      unfold deterministic
      rw [Real.mul_iInf_of_nonneg (sq_nonneg _)]
      refine le_ciInf fun D => ?_
      have h1 := (fixedC_anti h (runs_pos D.2.1) D.2.2).trans (hl D.1 D.2.1)
      have h2 := expected_eq h hn D.2.1
      have h3 := div_le_div_of_nonneg_right (hc _ D.2.1).2 ht'.le
      linarith only [h1,h2,h3,he]
    linarith
  · obtain ⟨D,hd,hr,hs⟩ := hu k hk
    have h1 := mul_le_mul_of_nonneg_left (deterministic_le f n hd hr) (sq_nonneg (scale n))
    have h2 := div_nonneg (hc D hd).1 ht'.le
    linarith only [h1,h2,hs,expected_eq h hn hd]

theorem deterministic_limit (h : H1Density f) {K : ℕ → ℕ} (hk : ∀ᶠ n in atTop, 0 < K n) :
    Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * deterministic f n (K n) - fixedC f (K n)) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [deterministic_uniform h hε,hk] with n hn hp
  rw [Real.dist_eq,sub_zero]
  exact hn _ hp

theorem deterministic_diverging (h : H1Density f) {K : ℕ → ℕ} (hk : Tendsto K atTop atTop) :
    Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * deterministic f n (K n)) atTop (𝓝 (limitingC f)) := by
  have h1 := (deterministic_limit h (hk.eventually (eventually_gt_atTop 0))).add
    ((fixedC_tendsto h).comp hk)
  simpa [Function.comp_def] using h1

theorem runLoss_int (h : H1Density f) (hn : 0 < n) (hk : 0 < k) :
    Integrable (fun X => runLoss f X k) (sampleLaw f n) := by
  have he (X : Fin n → ℝ) : runLoss f X k = runLoss (ext f) X k := by
    simp only [runLoss,histLoss_ext]
  have hm : Measurable (fun X : Fin n → ℝ => runLoss f X k) := by
    simp_rw [he]
    exact measurable_runLoss h.dens.cont hk
  obtain ⟨B,hb,hk'⟩ := feasible hk
  refine (hist_int h hn hb).mono' hm.aestronglyMeasurable (ae_of_all _ fun X => ?_)
  rw [Real.norm_of_nonneg (runLoss_nonneg f X k)]
  exact runLoss_le f X hb hk'

theorem oracle_mean_le (h : H1Density f) (hn : 0 < n) (hk : 0 < k) :
    (∫ X, runLoss f X k ∂sampleLaw f n) ≤ deterministic f n k := by
  have := feasible hk
  refine le_ciInf fun P => ?_
  exact integral_mono (runLoss_int h hn hk) (hist_int h hn P.2.1) fun X =>
    runLoss_le f X P.2.1 P.2.2

theorem oracle_upper (h : H1Density f) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, 0 < k →
      (n:ℝ)^(2/3:ℝ) * (∫ X, runLoss f X k ∂sampleLaw f n) < fixedC f k + ε := by
  filter_upwards [deterministic_uniform h hε,eventually_gt_atTop 0] with n he hn k hk
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (oracle_mean_le h hn hk) (by positivity))
    (by linarith [(abs_lt.mp (he k hk)).2])

end OracleCount.PseudoRegular
