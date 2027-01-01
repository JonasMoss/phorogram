import Survey.Rough

/-! The hypotheses of `Survey.Rough` hold for a density with a pole, (4/5) x^(-1/5) on (0,1] and 0 elsewhere. Run with
`lake env lean oracle/lean/Survey/RoughCheck.lean`. -/

open MeasureTheory Set Survey OracleCount.SquareRisk

example {x : ℝ} (hx : x ∈ Ioc (0:ℝ) 1) : Facts.pole x = 4/5 * x^(-(1/5):ℝ) := Facts.pole_eq hx

example : Rough Facts.pole where
  meas := Facts.pole_dens.meas
  nonneg := Facts.pole_dens.nonneg
  mass := Facts.pole_dens.mass
  four := by
    have h := (integrable_norm_rpow_iff Facts.pole_dens.meas.aestronglyMeasurable (by norm_num) (by norm_num)).mpr
      Facts.pole_dens.four
    refine Integrable.congr h (ae_of_all _ fun x => ?_)
    change ‖Facts.pole x‖ ^ (4:ENNReal).toReal = Facts.pole x ^ 4
    rw [Real.norm_of_nonneg (Facts.pole_dens.nonneg x), show (4:ENNReal).toReal = ((4:ℕ):ℝ) by norm_num,
      Real.rpow_natCast]
  rough := by
    refine ⟨7/10, by norm_num, 350, (roughLE_iff ?_).mp Facts.pole_rough⟩
    exact Facts.pole_dens.memLp.integrable_sq

#print axioms Survey.rough
