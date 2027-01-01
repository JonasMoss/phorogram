module

public import TameRisk.Fixed.Model

/-! # The mean of the costs of equal bins

As in `SquareRisk.Block.Average`, with the best equal bins of a block in place of its mesh partitions. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.TameRisk.Fixed
open GeneralPilot hiding bias
open SharpRisk JumpRisk FrequencyRule RoughRisk SquareRisk SquareRisk.Block

variable {f : ℝ → ℝ} {κ θ : ℝ} {n N M T k : ℕ}

/-- The mean over the points where f is positive of the block costs, cut off at κ. -/
def eqMean (f : ℝ → ℝ) (n N M : ℕ) (κ : ℝ) : ℝ :=
  ∫ x, {x | 0 < f x}.indicator (fun x => min (eqRisk f n N M ⌊(N:ℝ)*x⌋₊) κ) x ∂unitVol

variable (h : LDens f)
include h

/-- The blocks that do not meet the flat set. -/
theorem outside_le (hN : 0 < N) (hκ : 0 ≤ κ) {Z : Finset ℕ}
    (hZ : ∀ J < N, J ∉ Z → Disjoint (block N J) (flat f θ k)) :
    (∑ J ∈ Finset.range N \ Z, min (eqRisk f n N M J) κ)/N ≤
      eqMean f n N M κ + κ * unitVol.real (rest f θ k) := by
  classical
  have : IsFiniteMeasure unitVol := by unfold unitVol; infer_instance
  have h0 (J : ℕ) : 0 ≤ min (eqRisk f n N M J) κ := le_min (eqRisk_nonneg h _ _ _ _) hκ
  let F (J : ℕ) : ℝ := if J ∈ Z then 0 else min (eqRisk f n N M J) κ
  have e : ∑ J ∈ Finset.range N \ Z, min (eqRisk f n N M J) κ = ∑ J ∈ Finset.range N, F J := by
    rw [Finset.sdiff_eq_filter, Finset.sum_filter]
    exact Finset.sum_congr rfl fun J _ => by by_cases hJ : J ∈ Z <;> simp [F, hJ]
  have h1 : Integrable ({x | 0 < f x}.indicator
      fun x => min (eqRisk f n N M ⌊(N:ℝ)*x⌋₊) κ) unitVol :=
    (step_integrable (fun J => min (eqRisk f n N M J) κ) N).indicator h.pos_meas
  have h2 : Integrable ((rest f θ k).indicator fun _ => κ) unitVol :=
    (integrable_const κ).indicator (h.rest_meas θ k)
  have h3 : ∫ x, (rest f θ k).indicator (fun _ => κ) x ∂unitVol =
      κ * unitVol.real (rest f θ k) := by
    rw [integral_indicator (h.rest_meas θ k), setIntegral_const, smul_eq_mul, mul_comm]
  rw [e, ← step_integral F hN, eqMean, ← h3, ← integral_add h1 h2]
  refine integral_mono_ae (step_integrable F N) (h1.add h2) ?_
  filter_upwards [ae_Ioo] with x hx
  have hJ : ⌊(N:ℝ)*x⌋₊ < N := floor_lt ⟨hx.1.le, hx.2⟩ hN
  have a1 : 0 ≤ {x | 0 < f x}.indicator (fun x => min (eqRisk f n N M ⌊(N:ℝ)*x⌋₊) κ) x :=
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
    (hT : 0 < T) (M : ℕ) (hκ : 0 ≤ κ) :
    Tendsto (fun n : ℕ => eqMean f n (blocks T n) M κ) atTop
      (𝓝 (∫ x, {x | 0 < f x}.indicator (fun x => min (eqLim (RoughRisk.slope f x) (f x) T M) κ) x ∂unitVol)) := by
  have : IsFiniteMeasure unitVol := by unfold unitVol; infer_instance
  refine tendsto_integral_of_dominated_convergence (fun _ => κ) (fun n => ?_)
    (integrable_const κ) (fun n => ae_of_all _ fun x => ?_) ?_
  · exact ((step_measurable (fun J => min (eqRisk f n (blocks T n) M J) κ)
      _).indicator h.pos_meas).aestronglyMeasurable
  · refine (norm_indicator_le_norm_self _ _).trans ?_
    rw [Real.norm_of_nonneg (le_min (eqRisk_nonneg h _ _ _ _) hκ)]
    exact min_le_right _ _
  · filter_upwards [ae_Ioo, hd] with x hx hd
    by_cases h1 : x ∈ {x | 0 < f x}
    · simp only [indicator_of_mem h1]
      exact (eqRisk_tendsto h hT M hx.1.le (hd h1)).min tendsto_const_nhds
    · simp only [indicator_of_notMem h1]; exact tendsto_const_nhds

/-- The limit for long blocks. -/
theorem cut_limit (hs : AEStronglyMeasurable (RoughRisk.slope f) unitVol) (hκ : 0 ≤ κ) :
    Tendsto (fun q : ℕ => (∫ x, {x | 0 < f x}.indicator
        (fun x => min (eqLim (RoughRisk.slope f x) (f x) q (q^2)) (q*κ)) x ∂unitVol) / q) atTop
      (𝓝 (∫ x, {x | 0 < f x}.indicator (fun x => min (fixedC * roughRate f x) κ) x ∂unitVol)) := by
  have : IsFiniteMeasure unitVol := by unfold unitVol; infer_instance
  simp_rw [← integral_div]
  refine tendsto_integral_of_dominated_convergence (fun _ => κ) (fun q => ?_)
    (integrable_const κ) (fun q => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
  · have h1 := (eqLim_continuous q (q^2)).comp_aestronglyMeasurable
      (hs.prodMk h.meas.aestronglyMeasurable)
    exact ((((h1.aemeasurable.min aemeasurable_const).aestronglyMeasurable).indicator
      h.pos_meas).aemeasurable.div_const _).aestronglyMeasurable
  · have h1 := eqLim_nonneg (h.nonneg x) (RoughRisk.slope f x) q (q^2)
    have h2 : 0 ≤ min (eqLim (RoughRisk.slope f x) (f x) q (q^2)) (q*κ) :=
      le_min h1 (by positivity)
    have h3 : min (eqLim (RoughRisk.slope f x) (f x) q (q^2)) (q*κ) ≤ κ * q :=
      (min_le_right _ _).trans_eq (mul_comm _ _)
    simp only [indicator_apply]
    split_ifs
    · rw [Real.norm_of_nonneg (div_nonneg h2 (Nat.cast_nonneg _))]
      exact div_le_of_le_mul₀ (Nat.cast_nonneg _) hκ h3
    · simpa using hκ
  · by_cases hx : x ∈ {x | 0 < f x}
    · simp only [indicator_of_mem hx]
      refine ((eqLim_tendsto hx (RoughRisk.slope f x)).min
        (tendsto_const_nhds (x := κ))).congr' ?_
      filter_upwards [eventually_gt_atTop 0] with q hq
      have hq' : (0:ℝ) < q := by exact_mod_cast hq
      rw [← min_div_div_right hq'.le, mul_div_cancel_left₀ _ hq'.ne']
    · simp [indicator_of_notMem hx]

end OracleCount.TameRisk.Fixed
