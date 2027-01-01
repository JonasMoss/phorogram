import Survey.OneBest

/-! The hypotheses of `Survey.OneBest` hold for f = ½ + x and for the uniform density, best histograms exist, and the
axioms. Run with `lake env lean oracle/lean/Survey/OneBestCheck.lean`. -/

open MeasureTheory Set Filter Survey

example : ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ n : ℕ, (samples line n).real {X | ¬ ∀ s t, IsBest line X s → IsBest line X t →
    OneFunction.histogram n s = OneFunction.histogram n t} ≤ C * Real.exp (-(c * (n:ℝ)^(1/6:ℝ))) :=
  one_best (fun x hx => by unfold line; linarith [hx.1]) line_density.mass
    (contDiff_const.add contDiff_id).contDiffOn

/-- The uniform density is one flat piece. -/
example : ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ n : ℕ, (samples (fun _ => 1) n).real {X | ¬ ∀ s t, IsBest (fun _ => 1) X s →
    IsBest (fun _ => 1) X t → OneFunction.histogram n s = OneFunction.histogram n t} ≤
      C * Real.exp (-(c * (n:ℝ)^(1/6:ℝ))) :=
  one_best (fun _ _ => one_pos) (by simp) contDiffOn_const

/-- A best histogram exists for every sample in [0,1]. -/
example {n : ℕ} (hn : 0 < n) (X : Sample n) (hX : ∀ i, X i ∈ Icc (0:ℝ) 1) : ∃ s, IsBest line X s := by
  have hc : Continuous line := by unfold line; fun_prop
  have hf : FreeCuts.IsDensity (cut line) := by
    refine ⟨measurable_cut hc.continuousOn, fun x => indicator_nonneg (fun x hx => line_density.nonneg x hx) x,
      fun x hx => indicator_of_notMem hx _,
      (integrable_indicator_iff measurableSet_Icc).mpr hc.continuousOn.integrableOn_Icc, ?_⟩
    refine Eq.trans ?_ line_density.mass
    exact intervalIntegral.integral_congr fun x hx => cut_eq (by rwa [uIcc_of_le zero_le_one] at hx)
  obtain ⟨s, hs⟩ := FreeCuts.exists_optimal hf hn hX
  exact ⟨s, (isBest_iff hc.continuousOn X s).mpr hs⟩

#print axioms one_best
