module

public import SquareRisk.Block.Zeros
public import RoughRisk.Block.Upper

/-! # The mean of the block risks

The block risks are cut off at κ, and only the blocks that do not meet the flat set C count. Their
mean is at most that over the points where f is positive, plus κ times the measure of the other
zeros (`outside_le`). The first part has the limit of the model (`pos_average`). -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.SquareRisk.Block
open GeneralPilot hiding bias
open SharpRisk JumpRisk FrequencyRule RoughRisk

variable {f : ℝ → ℝ} {κ θ : ℝ} {n N m T k : ℕ}

/-- The block J of N. -/
def block (N J : ℕ) : Set ℝ := Icc ((J:ℝ)/N) (((J:ℝ)+1)/N)

/-- The mean over the points where f is positive of the block risks, cut off at κ. -/
def posMean (f : ℝ → ℝ) (n N m : ℕ) (κ : ℝ) : ℝ :=
  ∫ x, {x | 0 < f x}.indicator (fun x => min (blockRisk f n N m ⌊(N:ℝ)*x⌋₊) κ) x ∂unitVol

namespace LDens
variable (h : LDens f)
include h

theorem slopeRisk_nonneg (T k : ℕ) (x : ℝ) : 0 ≤ slopeRisk f T k x :=
  modelRisk_nonneg _ (h.nonneg x) (by positivity) _

theorem slopeRisk_meas (hs : AEStronglyMeasurable (RoughRisk.slope f) unitVol) (T k : ℕ) :
    AEStronglyMeasurable (slopeRisk f T k) unitVol :=
  (modelRisk_continuous (1/k) (T*k)).comp_aestronglyMeasurable
    (hs.norm.prodMk h.meas.aestronglyMeasurable)

theorem pos_meas : MeasurableSet {x | 0 < f x} := measurableSet_lt measurable_const h.meas

/-- The blocks that do not meet the flat set. -/
theorem outside_le (hN : 0 < N) (hκ : 0 ≤ κ) {Z : Finset ℕ}
    (hZ : ∀ J < N, J ∉ Z → Disjoint (block N J) (flat f θ k)) :
    (∑ J ∈ Finset.range N \ Z, min (blockRisk f n N m J) κ)/N ≤
      posMean f n N m κ + κ * unitVol.real (rest f θ k) := by
  classical
  have : IsFiniteMeasure unitVol := by unfold unitVol; infer_instance
  have h0 (J : ℕ) : 0 ≤ min (blockRisk f n N m J) κ := le_min (blockRisk_nonneg _ _ _ _ _) hκ
  let F (J : ℕ) : ℝ := if J ∈ Z then 0 else min (blockRisk f n N m J) κ
  have e : ∑ J ∈ Finset.range N \ Z, min (blockRisk f n N m J) κ = ∑ J ∈ Finset.range N, F J := by
    rw [Finset.sdiff_eq_filter, Finset.sum_filter]
    exact Finset.sum_congr rfl fun J _ => by by_cases hJ : J ∈ Z <;> simp [F, hJ]
  have h1 : Integrable ({x | 0 < f x}.indicator
      fun x => min (blockRisk f n N m ⌊(N:ℝ)*x⌋₊) κ) unitVol :=
    (step_integrable (fun J => min (blockRisk f n N m J) κ) N).indicator h.pos_meas
  have h2 : Integrable ((rest f θ k).indicator fun _ => κ) unitVol :=
    (integrable_const κ).indicator (h.rest_meas θ k)
  have h3 : ∫ x, (rest f θ k).indicator (fun _ => κ) x ∂unitVol =
      κ * unitVol.real (rest f θ k) := by
    rw [integral_indicator (h.rest_meas θ k), setIntegral_const, smul_eq_mul, mul_comm]
  rw [e, ← step_integral F hN, posMean, ← h3, ← integral_add h1 h2]
  refine integral_mono_ae (step_integrable F N) (h1.add h2) ?_
  filter_upwards [ae_Ioo] with x hx
  have hJ : ⌊(N:ℝ)*x⌋₊ < N := floor_lt ⟨hx.1.le, hx.2⟩ hN
  have a1 : 0 ≤ {x | 0 < f x}.indicator (fun x => min (blockRisk f n N m ⌊(N:ℝ)*x⌋₊) κ) x :=
    indicator_nonneg (fun _ _ => h0 _) x
  have a2 : 0 ≤ (rest f θ k).indicator (fun _ => κ) x := indicator_nonneg (fun _ _ => hκ) x
  simp only [F]
  split_ifs with hZJ
  · exact add_nonneg a1 a2
  rcases (h.nonneg x).eq_or_lt with h4 | h4
  · have hmem : x ∈ rest f θ k := ⟨h4.symm, fun hC => disjoint_left.mp (hZ _ hJ hZJ)
      ⟨floor_left hx.1.le hN, (floor_right x hN).le⟩ hC⟩
    rw [indicator_of_mem hmem]
    exact (min_le_right _ _).trans (le_add_of_nonneg_left a1)
  · have hmem : x ∈ {x | 0 < f x} := h4
    rw [indicator_of_mem hmem]
    exact le_add_of_nonneg_right a2

/-- The limit of the mean where f is positive. -/
theorem pos_average (hd : ∀ᵐ x ∂unitVol, 0 < f x → SlopeAt f x (RoughRisk.slope f x))
    (hT : 0 < T) (hk : 0 < k) (hκ : 0 ≤ κ) :
    Tendsto (fun n : ℕ => posMean f n (blocks T n) (T*k) κ) atTop
      (𝓝 (∫ x, {x | 0 < f x}.indicator (fun x => min (slopeRisk f T k x) κ) x ∂unitVol)) := by
  have : IsFiniteMeasure unitVol := by unfold unitVol; infer_instance
  refine tendsto_integral_of_dominated_convergence (fun _ => κ) (fun n => ?_)
    (integrable_const κ) (fun n => ae_of_all _ fun x => ?_) ?_
  · exact ((step_measurable (fun J => min (blockRisk f n (blocks T n) (T*k) J) κ)
      _).indicator h.pos_meas).aestronglyMeasurable
  · refine (norm_indicator_le_norm_self _ _).trans ?_
    rw [Real.norm_of_nonneg (le_min (blockRisk_nonneg _ _ _ _ _) hκ)]
    exact min_le_right _ _
  · filter_upwards [ae_Ioo, hd] with x hx hd
    by_cases h1 : x ∈ {x | 0 < f x}
    · simp only [indicator_of_mem h1]
      exact (slope_block h hT hk ⟨hx.1.le, hx.2⟩ (hd h1)).min tendsto_const_nhds
    · simp only [indicator_of_notMem h1]; exact tendsto_const_nhds

/-- The limit for T = k = q large is at most that of the model. -/
theorem cut_limit (hs : AEStronglyMeasurable (RoughRisk.slope f) unitVol) (hκ : 0 ≤ κ) :
    Tendsto (fun q : ℕ => (∫ x, min (slopeRisk f q q x) (q*κ) ∂unitVol) / q) atTop
      (𝓝 (∫ x, min (sharpC * roughRate f x) κ ∂unitVol)) := by
  have : IsFiniteMeasure unitVol := by unfold unitVol; infer_instance
  simp_rw [← integral_div]
  refine tendsto_integral_of_dominated_convergence (fun _ => κ) (fun q => ?_)
    (integrable_const κ) (fun q => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
  · exact (((h.slopeRisk_meas hs q q).aemeasurable.min aemeasurable_const).div_const
      _).aestronglyMeasurable
  · have h1 := h.slopeRisk_nonneg q q x
    rw [Real.norm_of_nonneg (div_nonneg (le_min h1 (by positivity)) (Nat.cast_nonneg _))]
    exact div_le_of_le_mul₀ (Nat.cast_nonneg _) hκ ((min_le_right _ _).trans_eq (mul_comm _ _))
  · have h1 := (modelRisk_tendsto (abs_nonneg (RoughRisk.slope f x)) (h.nonneg x)).min
      (tendsto_const_nhds (x := κ))
    rw [mul_comm |RoughRisk.slope f x|] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with q hq
    have hq' : (0:ℝ) < q := by exact_mod_cast hq
    rw [← min_div_div_right hq'.le, mul_div_cancel_left₀ _ hq'.ne']
    rfl

/-- The part where f is positive is at most the whole. -/
theorem pos_le (hs : AEStronglyMeasurable (RoughRisk.slope f) unitVol) (hκ : 0 ≤ κ) (T k : ℕ) :
    ∫ x, {x | 0 < f x}.indicator (fun x => min (slopeRisk f T k x) κ) x ∂unitVol ≤
      ∫ x, min (slopeRisk f T k x) κ ∂unitVol := by
  have : IsFiniteMeasure unitVol := by unfold unitVol; infer_instance
  have h0 (x : ℝ) : 0 ≤ min (slopeRisk f T k x) κ := le_min (h.slopeRisk_nonneg T k x) hκ
  have h1 : Integrable (fun x => min (slopeRisk f T k x) κ) unitVol :=
    (integrable_const κ).mono' ((h.slopeRisk_meas hs T k).aemeasurable.min
      aemeasurable_const).aestronglyMeasurable (ae_of_all _ fun x => by
        rw [Real.norm_of_nonneg (h0 x)]; exact min_le_right _ _)
  exact integral_mono (h1.indicator h.pos_meas) h1 fun x =>
    indicator_le_self' (fun _ _ => h0 _) x

end LDens
end OracleCount.SquareRisk.Block
