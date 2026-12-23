import GeneralPilot

/-! Axiom audit and tests for general pilots. -/

open OracleCount OracleCount.GeneralPilot MeasureTheory Set Filter
open scoped Topology

-- Compact comparison
#print axioms oracleLoss_eq
#print axioms oracle_risk
#print axioms compact_excess
#print axioms compact_count_upper
#print axioms compact_risk_of_oracle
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

#check @compact_risk_of_oracle
#check @projected_fitsWell
#check @cvSpline_fitsWell
#check @data_driven_histogram

/-- The oracle pilot: the projection of f itself. -/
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

/-- (D) forces the clipped slope error to be small: it is not trivially satisfiable. -/
theorem slope_conseq {f : ℝ → ℝ} {g : ∀ n : ℕ, (Fin n → ℝ) → ℝ → ℝ} (hf : H1Density f)
    (h : SlopeClose f g) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => (sampleLaw f n).real
      {X | ε ≤ ∫ x in (0:ℝ)..1, min 1 |deriv (g n X) x - deriv f x|}) atTop (𝓝 0) := by
  obtain ⟨r, ν, W, H⟩ := h
  have hp := sampleLaw_prob hf
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_
    (H.small (ε/2) (by positivity))
  filter_upwards [H.bound, H.window, H.r_lim.eventually (gt_mem_nhds (half_pos hε))] with n h1 h2 h3
  refine measureReal_mono ?_
  intro X hX
  simp only [mem_ofPred_eq] at hX ⊢
  have hWi : Integrable (fun x => min 1 (W n X x)) unitVol := by
    have : IsFiniteMeasure unitVol := inferInstance
    refine Integrable.of_bound (C := 1) ?_ ?_
    · exact (measurable_const.min ((H.W_meas n).comp measurable_prodMk_left)).aestronglyMeasurable
    · exact Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (le_min zero_le_one (H.W_nonneg n X x))]; exact min_le_left _ _
  have hri : Integrable (r n) unitVol :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp (H.r_int n)
  have key : ∫ x in (0:ℝ)..1, min 1 |deriv (g n X) x - deriv f x| ≤
      (∫ x in (0:ℝ)..1, r n x) + ∫ x in (0:ℝ)..1, min 1 (W n X x) := by
    rw [unitVol_int, unitVol_int, unitVol_int, ← integral_add hri hWi]
    refine integral_mono_of_nonneg (Eventually.of_forall fun x => le_min zero_le_one (abs_nonneg _))
      (hri.add hWi) ?_
    filter_upwards [h1 X, ae_restrict_mem measurableSet_Ioc] with x hx hm
    have hw := h2 X x (Ioc_subset_Icc_self hm) x (Ioc_subset_Icc_self hm)
      (by rw [sub_self, abs_zero]; positivity)
    have hr := H.r_nonneg n x
    show min 1 _ ≤ r n x + min 1 (W n X x)
    rcases le_total 1 (W n X x) with h | h
    · rw [min_eq_left h]; exact (min_le_left _ _).trans (by linarith)
    · rw [min_eq_right h]; exact (min_le_right _ _).trans (by linarith)
  linarith

/-- The pilot f(x) + x violates (D). -/
theorem not_slope {f : ℝ → ℝ} (hf : H1Density f) : ¬ SlopeClose f (fun _ _ x => f x + x) := by
  intro h
  have hp := sampleLaw_prob hf
  have h1 := slope_conseq hf h (ε := 1) one_pos
  have hd : ∀ᵐ x ∂unitVol, DifferentiableAt ℝ f x := by
    have h2 : ∀ᵐ x : ℝ, x ≠ 1 := by simp [ae_iff, measure_singleton]
    have h3 := hf.ac.ae_differentiableAt
    filter_upwards [ae_restrict_of_ae h2, ae_restrict_of_ae h3, ae_restrict_mem measurableSet_Ioc]
      with x hx h4 hm
    exact h4 (by rw [uIcc_of_le zero_le_one]; exact Ioc_subset_Icc_self hm)
  have e : ∫ x in (0:ℝ)..1, min 1 |deriv (fun x => f x + x) x - deriv f x| = 1 := by
    rw [unitVol_int, integral_congr_ae (g := fun _ => (1:ℝ)), ← unitVol_int]
    · simp
    · filter_upwards [hd] with x hx
      have : deriv (fun x => f x + x) x = deriv f x + 1 := (hx.hasDerivAt.add (hasDerivAt_id' x)).deriv
      simp [this]
  simp only [e, le_refl, ofPred_true, probReal_univ] at h1
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h1)

/-- g = f itself, without projection, satisfies (D). -/
theorem oracle_slope {f : ℝ → ℝ} (hf : H1Density f) : SlopeClose f (fun _ _ => f) :=
  ⟨fun _ _ => 0, fun _ _ _ => 0, fun _ _ _ => 0,
   { ac := fun _ _ => hf.ac
     r_nonneg := fun _ _ => le_rfl
     r_int := fun _ => by simp
     r_lim := by simp
     ν_nonneg := fun _ _ _ => le_rfl
     bound := Eventually.of_forall fun _ _ => Eventually.of_forall fun _ => by simp
     W_nonneg := fun _ _ _ => le_rfl
     W_meas := fun _ => measurable_const
     window := Eventually.of_forall fun _ _ _ _ _ _ _ => le_rfl
     small := fun ε hε => by simp [hε.not_ge] }⟩
