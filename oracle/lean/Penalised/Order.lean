module
public import Penalised.Positive
public import Penalised.Estimator
public import SharpRisk.Main
import Mathlib.Tactic

/-! Matching bounds for the mean risk on each nonconstant H¹ density.
The lower estimate compares with a stronger oracle allowed to see the truth. -/
open MeasureTheory Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.Penalised
open GeneralPilot

variable {f : ℝ → ℝ} {w : ℕ → ℝ} {c : ℝ}

/-- The constants work simultaneously for every near-maximiser in the stated budget.
The mean is the ordinary integrated squared error under the iid sample law. -/
theorem h1_mise_order (hf : H1Density f) (hne : Nonconstant f) (hc : 0 < c)
    (hw : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ) * w n) atTop (𝓝 c))
    {T : ℝ} (hT : 0 ≤ T) :
    ∃ m M : ℝ, 0 < m ∧ ∀ᶠ n : ℕ in atTop,
      ∀ (price δ : ℝ), 0 ≤ price → 0 ≤ δ → price + w n * δ ≤ T →
      ∀ (fit : (Fin n → ℝ) → Bins),
      AEStronglyMeasurable (fun X => histLoss f X (fit X)) (sampleLaw f n) →
      (∀ᵐ X ∂sampleLaw f n, NearMax (w n) δ (lsScore X price) (fit X)) →
      Integrable (fun X => histLoss f X (fit X)) (sampleLaw f n) ∧
      (n:ℝ)^(2/3:ℝ) * (∫ X, histLoss f X (fit X) ∂sampleLaw f n) ∈ Set.Icc m M := by
  obtain ⟨M,_,hM⟩ := h1_expected_rate hf hc hw hT
  let R := SharpRisk.sharpC * ∫ x in (0:ℝ)..1, (f x * |deriv f x|)^(2/3:ℝ)
  have hR : 0 < R := mul_pos SharpRisk.sharpC_pos (factor_pos hf hne)
  refine ⟨R/2,M,half_pos hR,?_⟩
  filter_upwards [hM,(SharpRisk.oracle_tendsto hf).eventually_const_lt (half_lt_self hR),
    eventually_gt_atTop 0] with n hn hlow hn'
  intro price δ hp hd ht fit hm hfit
  have hb := hn price δ hp hd ht fit hm hfit
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast hn'
  have hi := (integrable_const_mul_iff
    (isUnit_iff_ne_zero.mpr (by positivity : (n:ℝ)^(2/3:ℝ) ≠ 0))
    (fun X => histLoss f X (fit X))).mp hb.int
  refine ⟨hi, hlow.le.trans ?_, ?_⟩
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine integral_mono_of_nonneg (Eventually.of_forall (oracleLoss_nonneg f)) hi ?_
    filter_upwards [hfit] with X hX
    exact oracleLoss_le f X hX.valid.1
  · have hu := hb.mean
    unfold scaledLoss at hu
    rw [integral_const_mul] at hu
    exact hu

/-- End-to-end result for the sample-only choice. No fit, integrability, or
measurability assumption is needed here. -/
theorem estimator_order (hf : H1Density f) (hne : Nonconstant f)
    {price δ : ℝ} (hp : 0 ≤ price) (hd : 0 < δ) (hc : 0 < c)
    (hw : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ) * w n) atTop (𝓝 c)) :
    ∃ m M : ℝ, 0 < m ∧ ∀ᶠ n : ℕ in atTop,
      let L := fun X => histLoss f X (estimator n (w n) price δ X)
      Integrable L (sampleLaw f n) ∧
      (n:ℝ)^(2/3:ℝ) * (∫ X, L X ∂sampleLaw f n) ∈ Set.Icc m M := by
  obtain ⟨m,M,hm,ha⟩ := h1_mise_order hf hne hc hw (add_nonneg hp hd.le)
  refine ⟨m,M,hm,?_⟩
  filter_upwards [ha,width_window hc zero_lt_one hw] with n hn h
  obtain ⟨hcode,hmax⟩ := estimator_spec n h.2.1 h.2.2.1 hp hd
  exact hn price δ hp hd.le
    (add_le_add_right (mul_le_of_le_one_left hd.le h.2.2.1) _) _
    (hcode.loss_measurable hf (fun X => (hmax X).valid.1)).aestronglyMeasurable
    (Eventually.of_forall hmax)

end OracleCount.Penalised
