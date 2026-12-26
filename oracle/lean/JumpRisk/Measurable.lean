module

public import JumpRisk.Interface

/-! # The oracle loss is measurable for functions in L²

`oracleLoss_lt_grid_l2`: grid partitions, of which there are countably many, come arbitrarily
close to the best fit to any g in L²(0,1]. This holds for continuous g, and these are dense. So
the oracle loss is measurable, also for an estimate computed from the sample. Densities of
bounded variation are bounded, so their oracle loss is bounded and integrable. -/

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.JumpRisk
open GeneralPilot FrequencyRule
variable {n : ℕ} {f g : ℝ → ℝ}

/-- Continuous functions are dense in L²(0,1]. -/
theorem exists_cont_near (hg : MemLp g 2 unitVol) {ε : ℝ} (hε : 0 < ε) :
    ∃ u : ℝ → ℝ, Continuous u ∧ MemLp u 2 unitVol ∧ √(sqDist g u) ≤ ε := by
  obtain ⟨u, h1, h2⟩ := hg.exists_boundedContinuous_eLpNorm_sub_le ENNReal.ofNat_ne_top
    (ENNReal.ofReal_pos.mpr hε).ne'
  refine ⟨u, u.continuous, h2, ?_⟩
  rw [sqrt_sqDist hg h2, ← MemLp.toLp_sub, Lp.norm_toLp]
  exact ENNReal.toReal_le_of_le_ofReal hε.le h1

/-- **Grid partitions suffice** for every g in L²(0,1]. -/
theorem oracleLoss_lt_grid_l2 (hg : MemLp g 2 unitVol) (X : Fin n → ℝ) {v : ℝ}
    (hv : oracleLoss g X < v) : ∃ i : GridCandidate, histLoss g X i.2.val < v := by
  have : Nonempty {C : Bins // FreePartition C} := ⟨⟨_, (unit_partition (G := 1) (by decide)).free⟩⟩
  obtain ⟨C, hC⟩ := exists_lt_of_ciInf_lt hv
  have h0 := Real.sqrt_lt_sqrt (histLoss_nonneg _ _ _) hC
  obtain ⟨u, hu, hu2, hd⟩ := exists_cont_near hg (div_pos (sub_pos.mpr h0) three_pos)
  have h1 := sqrt_sqDist_tri (histogram_memLp X C) hg hu2
  simp only [← histLoss_eq_sqDist] at h1
  have h2 : oracleLoss u X < (√v - √(sqDist g u)) ^ 2 := by
    refine (oracleLoss_le u X C.2).trans_lt ((Real.sqrt_lt' ?_).mp ?_) <;>
      linarith [Real.sqrt_nonneg (histLoss g X C)]
  obtain ⟨i, hi⟩ := oracleLoss_lt_grid hu X h2
  refine ⟨i, lt_of_not_ge fun h => ?_⟩
  have h3 := sqrt_sqDist_tri (histogram_memLp X i.2.val) hu2 hg
  rw [sqDist_comm u g] at h3
  simp only [← histLoss_eq_sqDist] at h3
  have h4 := (Real.sqrt_lt' (by linarith [Real.sqrt_nonneg (histLoss g X C)])).mpr hi
  linarith [Real.sqrt_le_sqrt h]

/-- The oracle loss of an estimate computed from the sample is measurable. -/
theorem measurable_oracleLoss_l2 {q : (Fin n → ℝ) → ℝ → ℝ} (hq : L2Pilot q) :
    Measurable fun X => oracleLoss (q X) X := by
  refine measurable_of_Iio fun v => ?_
  have h : (fun X => oracleLoss (q X) X) ⁻¹' Iio v =
      ⋃ i : GridCandidate, {X | histLoss (q X) X i.2.val < v} := by
    ext X
    simp only [mem_preimage, mem_Iio, mem_iUnion, mem_ofPred_eq]
    exact ⟨oracleLoss_lt_grid_l2 (hq.memLp X) X, fun ⟨i, hi⟩ =>
      (oracleLoss_le _ X (mem_gridPartitions.mp i.2.property).free).trans_lt hi⟩
  rw [h]
  exact MeasurableSet.iUnion fun i =>
    measurableSet_lt (measurable_histLoss hq.meas _) measurable_const

theorem histLoss_congr_ae (h : f =ᵐ[unitVol] g) (X : Fin n → ℝ) (B : Bins) :
    histLoss f X B = histLoss g X B := by
  rw [histLoss_eq_sqDist, histLoss_eq_sqDist, sqDist_eq, sqDist_eq]
  exact integral_congr_ae (h.mono fun x hx => by simp only [hx])

/-- The loss of a fixed partition is measurable for a fixed f in L²(0,1]. -/
theorem measurable_histLoss_memLp (hf : MemLp f 2 unitVol) (B : Bins) :
    Measurable fun X : Fin n → ℝ => histLoss f X B := by
  simp_rw [histLoss_congr_ae hf.aestronglyMeasurable.ae_eq_mk]
  exact measurable_histLoss (g := fun _ => hf.aestronglyMeasurable.mk f)
    (hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable.comp measurable_snd) B

/-- The oracle loss is measurable for a fixed f in L²(0,1]. -/
theorem measurable_oracleLoss_memLp (hf : MemLp f 2 unitVol) (n : ℕ) :
    Measurable (oracleLoss (n := n) f) := by
  have e : oracleLoss (n := n) f = fun X => oracleLoss (hf.aestronglyMeasurable.mk f) X := by
    funext X
    simp only [oracleLoss, histLoss_congr_ae hf.aestronglyMeasurable.ae_eq_mk]
  rw [e]
  exact measurable_oracleLoss_l2 (q := fun _ => hf.aestronglyMeasurable.mk f)
    ⟨hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable.comp measurable_snd,
      fun _ => (memLp_congr_ae hf.aestronglyMeasurable.ae_eq_mk).mp hf⟩

/-! ### Densities of bounded variation -/

/-- A density of bounded variation is bounded on [0,1]. -/
theorem BVDensity.bounded (h : BVDensity f) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ Icc (0:ℝ) 1, |f x| ≤ M := by
  have h0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  refine ⟨(eVariationOn f (Icc 0 1)).toReal + |f 0|, by positivity, fun x hx => ?_⟩
  have h1 := h.bv.dist_le hx h0
  rw [Real.dist_eq] at h1
  linarith [abs_sub_abs_le_abs_sub (f x) (f 0)]

theorem BVDensity.aemeasurable (h : BVDensity f) : AEMeasurable f unitVol := by
  obtain ⟨p, q, hp, hq, rfl⟩ := h.bv.locallyBoundedVariationOn.exists_monotoneOn_sub_monotoneOn
  exact ((aemeasurable_restrict_of_monotoneOn measurableSet_Icc hp).sub
    (aemeasurable_restrict_of_monotoneOn measurableSet_Icc hq)).mono_measure
      (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)

theorem BVDensity.memLp (h : BVDensity f) : MemLp f 2 unitVol := by
  obtain ⟨M, -, hM⟩ := h.bounded
  refine MemLp.of_bound h.aemeasurable.aestronglyMeasurable M ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  exact hM x (Ioc_subset_Icc_self hx)

theorem BVDensity.prob (h : BVDensity f) : IsProbabilityMeasure (densLaw f) where
  measure_univ := by
    have h0 : 0 ≤ᵐ[unitVol] f := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      exact h.nonneg x (Ioc_subset_Icc_self hx)
    have h1 := h.mass
    rw [intervalIntegral.integral_of_le zero_le_one] at h1
    rw [densLaw, withDensity_apply _ .univ, Measure.restrict_univ, ← unitVol,
      ← ofReal_integral_eq_lintegral_ofReal (h.memLp.integrable one_le_two) h0]
    exact h1 ▸ ENNReal.ofReal_one

theorem BVDensity.sampleLaw_prob (h : BVDensity f) (n : ℕ) :
    IsProbabilityMeasure (sampleLaw f n) := by
  have := h.prob; infer_instance

/-- The oracle loss is at most the loss of a single bin, which is bounded. -/
theorem BVDensity.oracleLoss_bound (h : BVDensity f) :
    ∃ C : ℝ, ∀ (n : ℕ) (X : Fin n → ℝ), oracleLoss f X ≤ C := by
  obtain ⟨M, hM0, hM⟩ := h.bounded
  refine ⟨(1 + M) ^ 2, fun n X => ?_⟩
  refine (oracleLoss_le f X (unit_partition (G := 1) (by decide)).free).trans ?_
  have hs : |sampleMass X 0 1| ≤ 1 := by
    rw [sampleMass_card, abs_of_nonneg (by positivity)]
    refine div_le_one_of_le₀ ?_ n.cast_nonneg
    exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
  have hb : ∀ x ∈ uIoc (0:ℝ) 1, ‖(histogram X {(0,1)} x - f x) ^ 2‖ ≤ (1 + M) ^ 2 := by
    intro x hx
    rw [uIoc_of_le zero_le_one] at hx
    have h1 : |histogram X {(0,1)} x| ≤ 1 := by
      simp only [histogram, Finset.sum_singleton, sampleHeight, sub_zero, div_one, indicator_apply]
      split_ifs <;> simp [hs]
    rw [norm_pow, Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans
      (add_le_add h1 (hM x (Ioc_subset_Icc_self hx)))) 2
  have := intervalIntegral.norm_integral_le_of_norm_le_const hb
  rw [sub_zero, abs_one, mul_one] at this
  exact (le_abs_self _).trans this

/-- The oracle loss is integrable at every sample size. -/
theorem BVDensity.integrable_oracleLoss (h : BVDensity f) (n : ℕ) :
    Integrable (oracleLoss f) (sampleLaw f n) := by
  have := h.sampleLaw_prob n
  obtain ⟨C, hC⟩ := h.oracleLoss_bound
  refine .of_bound (measurable_oracleLoss_memLp h.memLp n).aestronglyMeasurable C
    (ae_of_all _ fun X => ?_)
  rw [Real.norm_of_nonneg (oracleLoss_nonneg f X)]
  exact hC n X

end OracleCount.JumpRisk
