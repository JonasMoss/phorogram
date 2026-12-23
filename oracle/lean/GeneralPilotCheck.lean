import GeneralPilot

/-! Axiom audit and tests for general pilots. -/

open OracleCount OracleCount.GeneralPilot MeasureTheory Set Filter
open scoped Topology

-- Compact comparison
#print axioms oracleLoss_eq
#print axioms oracle_risk
#print axioms compact_excess
#print axioms compact_count_upper
#print axioms compact_risk_sharp
#print axioms exists_rule
-- Linear splines
#print axioms slope_tendsto
#print axioms nodal_error
#print axioms slopeClose_of_spline
#print axioms hatKernel_good
#print axioms projected_pilot
-- Cross-validation
#print axioms selection_bound
#print axioms pairMean_sq_le
#print axioms linPilot_risk
#print axioms linPilot_error
#print axioms cv_risk
#print axioms cv_risk_table
-- Main results
#print axioms projected_fitsWell
#print axioms cvSpline_fitsWell
#print axioms data_driven_histogram

#check @compact_risk_sharp
#check @projected_fitsWell
#check @cvSpline_fitsWell
#check @data_driven_histogram

/-- The oracle pilot g = f is allowed. -/
example {f : ℝ → ℝ} (h : H1Density f) :
    FitsWell f (fun n _ => hatProj (grid n) (ext f)) (fun n => (max n 1 : ℝ)^(-1:ℝ)) := by
  have hc : Continuous (ext f) := h.dens.cont
  have hz : sqDist (ext f) f = 0 := by
    refine (intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) fun x hx => ?_).trans (by simp)
    rw [uIcc_of_le zero_le_one] at hx
    simp [ext_eq hx]
  have hm : MemLp (ext f) 2 unitVol := by
    refine (h1_memLp h).ae_eq ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact (ext_eq (Ioc_subset_Icc_self hx)).symm
  refine projected_fitsWell h (q := fun _ _ => ext f)
    ⟨fun n => ⟨hc.measurable.comp measurable_snd, fun _ => hm⟩, ?_, ?_⟩
    (fun n => by positivity) ?_
  · exact Eventually.of_forall fun n => by simp [hz]
  · simp [hz]
  · have h1 : Tendsto (fun n : ℕ => (n:ℝ)^(-(1/3):ℝ)) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
    rw [max_eq_left hn', ← Real.rpow_add (by linarith)]; norm_num

/-- The class is not empty: the density 1/2 + x. -/
example : H1Density density := density_h1
