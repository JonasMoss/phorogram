module

public import PseudoRegular.StageD
public import PseudoRegular.RunRatio
public import PseudoRegular.StageB
import Mathlib.Tactic

/-! # Matching the critical and subcritical run limits -/

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular
open GeneralPilot AlmostSure

variable {f : ℝ → ℝ}

/-- A strict gap would persist along a sufficiently slowly decreasing ratio,
contradicting the subcritical limit for a diverging number of runs. -/
theorem runTop_eq (h : H1Density f) : runTop f = limitingC f := by
  classical
  refine le_antisymm (runTop_le h) ?_
  by_contra! hgap
  obtain ⟨C,hlo,hhi⟩ := exists_between hgap
  let r (i : ℕ) : ℝ := 1 / ((i:ℝ)+1)
  let B (i n : ℕ) := ⌊r i * scale n⌋₊
  let P (n i : ℕ) := i ≤ B i n ∧
    (n:ℝ)^(2/3:ℝ) * (∫ X, runLoss f X (B i n) ∂sampleLaw f n) < C
  have hp (i : ℕ) : ∀ᶠ n in atTop, P n i := by
    have hr : 0 < r i := by unfold r; positivity
    filter_upwards [(critical_mean h hr (critical_floor hr)).eventually_lt_const
        ((capG_le_top h hr).trans_lt hlo),
      scale_limit.eventually (eventually_ge_atTop ((i:ℝ)/r i))] with n hn hn'
    refine ⟨Nat.le_floor ?_,hn⟩
    rw [mul_comm]
    exact (div_le_iff₀ hr).mp hn'
  let j (n : ℕ) := Nat.findGreatest (P n) n
  have hj : Tendsto j atTop atTop := by
    refine tendsto_atTop.2 fun i => ?_
    filter_upwards [eventually_ge_atTop i,hp i] with n hn hni
    exact Nat.le_findGreatest hn hni
  have hP : ∀ᶠ n in atTop, P n (j n) := by
    filter_upwards [hp 0] with n hn
    exact Nat.findGreatest_spec (Nat.zero_le n) hn
  let K (n : ℕ) := B (j n) n
  have hK : Tendsto K atTop atTop :=
    tendsto_atTop_mono' atTop (hP.mono fun n hn => hn.1) hj
  have hk : Subcritical K := by
    refine ⟨hK.eventually (eventually_gt_atTop 0),
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hj) ?_ ?_⟩
    · filter_upwards [eventually_gt_atTop 0] with n hn
      exact div_nonneg (Nat.cast_nonneg _) (scale_pos hn).le
    · filter_upwards [eventually_gt_atTop 0] with n hn
      apply (div_le_iff₀ (scale_pos hn)).mpr
      exact Nat.floor_le (mul_nonneg (show 0 ≤ r (j n) by unfold r; positivity) (scale_pos hn).le)
  have : IsProbabilityMeasure (densLaw f) := by rw [← h.law_ext]; exact h.dens.prob
  have hm := run_mean_of_l1 h hk.1
    (subcritical_limit (μ := seqLaw f) (Z := first) h hk
      (fun n => ⟨(measurable_first n).aemeasurable,first_law (densLaw f) n⟩)
      ((fixedC_tendsto h).comp hK)).2
  obtain ⟨n,hn,hn'⟩ := (hP.and (hm.eventually_const_lt hhi)).exists
  exact hn.2.not_ge hn'.le

theorem capG_tendsto_limitingC (h : H1Density f) :
    Tendsto (capG f) (𝓝[>] 0) (𝓝 (limitingC f)) := by
  rw [← runTop_eq h]
  exact capG_tendsto_zero h

theorem runG_tendsto_limitingC (h : H1Density f) :
    Tendsto (runG f) atTop (𝓝 (limitingC f)) := by
  rw [← runTop_eq h]
  exact runG_tendsto_atTop h

end OracleCount.PseudoRegular
