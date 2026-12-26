module

public import PseudoRegular.RobustBound
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Real
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

local notation "Path" => C(unitInterval, ℝ)

variable {μ : Measure Path} [IsProbabilityMeasure μ] {k : ℕ} {δ L p ε r : ℝ}

theorem RobustBound.pinned (h : RobustBound μ k δ L p ε) :
    pinnedBound (μ.map unitBridge) k δ L p ε := by
  intro a b ha hb
  have hm : Measurable (pinnedPaths a b) :=
    (pinnedPaths_continuous.comp ((continuous_const (y := (a,b))).prodMk continuous_id)).measurable
  have he := Measure.pi_map_pi (μ := fun _ : ChainRow k => μ)
    (f := fun _ => unitBridge) (fun _ => unitBridge_meas.aemeasurable)
  have hu : Measurable (fun x : ChainPaths k => fun i => unitBridge (x i)) :=
    Measurable.of_eval fun i => unitBridge_meas.comp (measurable_pi_apply i)
  rw [← he,measureReal_def,Measure.map_apply hu (hm chainRobust_closed.measurableSet)]
  exact h a b ha hb

theorem robust_induction (hδ : δ ≤ 1) (hp : p ≤ 1/2) (hr : 0 < r) (hr1 : r < 1)
    (step : ∀ ε : ℝ, 0 < ε → RobustBound μ k δ L p ε → RobustBound μ k δ L p (r*ε)) :
    RobustBound μ k δ L p 0 := by
  let ν := Measure.pi fun _ : ChainRow k => μ
  obtain ⟨R,hR,hi⟩ := chainRobust_base ν
  let e := fun j : ℕ => r^j * R
  have he (j : ℕ) : RobustBound μ k δ L p (e j) := by
    induction j with
    | zero =>
      simp only [e,pow_zero,one_mul]
      exact fun a b ha hb => hp.trans (hi a b ha hb δ L hδ)
    | succ j ih =>
      rw [show e (j+1) = r * e j by unfold e; rw [pow_succ']; ring]
      exact step (e j) (by unfold e; positivity) ih
  have hm : Antitone e := by
    refine antitone_nat_of_succ_le fun j => ?_
    unfold e
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity) hr1.le) hR.le
  have ht : Tendsto e atTop (nhds 0) := by
    simpa [e] using (tendsto_pow_atTop_nhds_zero_of_lt_one hr.le hr1).mul_const R
  intro a b ha hb
  have hv : Measurable (bridgePaths a b) := bridgePaths_meas _ _
  have hw := tendsto_measure_iInter_atTop (μ := ν)
    (s := fun j => bridgePaths a b ⁻¹' chainRobust k δ L (e j))
    (fun _ => (hv chainRobust_closed.measurableSet).nullMeasurableSet)
    (fun _ _ h => Set.preimage_mono (chainRobust_mono (hm h))) ⟨0,measure_ne_top _ _⟩
  rw [← Set.preimage_iInter,chainRobust_exact hm ht] at hw
  exact ge_of_tendsto' ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp hw)
    fun j => he j a b ha hb

end OracleCount.PseudoRegular
