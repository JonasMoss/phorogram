module

public import RegularSecond.Select.Diff

/-! # Densities on [0,1]: basic facts and finite sums over bins -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond

variable {f f' v : ℝ → ℝ} {A C : ℝ} {m n j l : ℕ}

/-- The slope of a density, in the form used from now on. -/
theorem UnitDensity.slopeData (hf : UnitDensity f f') : ∃ (v : ℝ → ℝ) (C : ℝ),
    Slope v (slopeEnergy f') C ∧ Prim f v := by
  obtain ⟨v, C, h, hv⟩ := hf.version
  refine ⟨v, C, h, fun x hx => ?_⟩
  rw [hf.ftc x hx, intervalIntegral.integral_of_le hx.1, intervalIntegral.integral_of_le hx.1]
  congr 1
  refine setIntegral_congr_ae measurableSet_Ioc ?_
  filter_upwards [hv] with t ht h1
  exact (ht ⟨h1.1.le, h1.2.trans hx.2⟩).symm

theorem UnitDensity.continuousOn (hf : UnitDensity f f') : ContinuousOn f (Icc 0 1) := by
  obtain ⟨v, C, h, hp⟩ := hf.slopeData
  exact hp.continuousOn h

theorem UnitDensity.eq_indicator (hf : UnitDensity f f') : f = (Icc (0:ℝ) 1).indicator f := by
  ext x
  by_cases hx : x ∈ Icc (0:ℝ) 1
  · rw [indicator_of_mem hx]
  · rw [indicator_of_notMem hx, hf.outside x hx]

theorem UnitDensity.measurable (hf : UnitDensity f f') : Measurable f := by
  obtain ⟨v, C, h, hp⟩ := hf.slopeData
  have h1 : f = (Icc (0:ℝ) 1).indicator fun x => f 0 + ∫ t in (0:ℝ)..x, v t := by
    rw [hf.eq_indicator]
    exact indicator_congr fun x hx => by rw [← hf.eq_indicator]; exact hp x hx
  rw [h1]
  exact (continuous_const.add (intervalIntegral.continuous_primitive h.intervalIntegrable
    0)).measurable.indicator measurableSet_Icc

theorem UnitDensity.bounded (hf : UnitDensity f f') : ∃ F : ℝ, 1 ≤ F ∧ ∀ x, f x ≤ F := by
  obtain ⟨F, hF⟩ := isCompact_Icc.bddAbove_image hf.continuousOn
  refine ⟨max F 1, le_max_right _ _, fun x => ?_⟩
  by_cases hx : x ∈ Icc (0:ℝ) 1
  · exact (hF (mem_image_of_mem f hx)).trans (le_max_left _ _)
  · rw [hf.outside x hx]; exact zero_le_one.trans (le_max_right _ _)

theorem UnitDensity.integrable (hf : UnitDensity f f') : Integrable f := by
  rw [hf.eq_indicator]
  exact hf.continuousOn.integrableOn_Icc.integrable_indicator measurableSet_Icc

theorem UnitDensity.memLp (hf : UnitDensity f f') : MemLp f 2 volume := by
  obtain ⟨F, hF, h⟩ := hf.bounded
  rw [memLp_two_iff_integrable_sq hf.measurable.aestronglyMeasurable]
  refine (hf.integrable.const_mul F).mono' (hf.measurable.pow_const 2).aestronglyMeasurable
    (.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  nlinarith [h x, hf.nonneg x]

theorem UnitDensity.integral_eq (hf : UnitDensity f f') {g : ℝ → ℝ} (hg : ∀ x, f x = 0 → g x = 0) :
    ∫ x, g x = ∫ x in (0:ℝ)..1, g x := by
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc,
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => hg x (hf.outside x hx)]

theorem UnitDensity.mass_one (hf : UnitDensity f f') : ∫ x, f x = 1 := by
  rw [hf.integral_eq fun _ h => h, hf.mass]

/-- The law of one observation. -/
theorem UnitDensity.isProbability (hf : UnitDensity f f') :
    IsProbabilityMeasure (volume.withDensity fun x => ENNReal.ofReal (f x)) := by
  constructor
  rw [withDensity_apply _ .univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hf.integrable (.of_forall hf.nonneg), hf.mass_one,
    ENNReal.ofReal_one]

theorem UnitDensity.isProbability_sample (hf : UnitDensity f f') (n : ℕ) :
    IsProbabilityMeasure (sampleLaw f n) := by
  have := hf.isProbability
  unfold sampleLaw
  infer_instance

theorem UnitDensity.law_real (hf : UnitDensity f f') {s : Set ℝ} (hs : MeasurableSet s) :
    (volume.withDensity fun x => ENNReal.ofReal (f x)).real s = ∫ x in s, f x := by
  rw [measureReal_def, withDensity_apply _ hs,
    ← ofReal_integral_eq_lintegral_ofReal hf.integrable.integrableOn (.of_forall hf.nonneg),
    ENNReal.toReal_ofReal (setIntegral_nonneg hs fun x _ => hf.nonneg x)]

theorem UnitDensity.integral_law (hf : UnitDensity f f') (u : ℝ → ℝ) :
    ∫ x, u x ∂(volume.withDensity fun x => ENNReal.ofReal (f x)) = ∫ x, f x * u x := by
  rw [integral_withDensity_eq_integral_toReal_smul
    (hf.measurable.ennreal_ofReal) (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp [ENNReal.toReal_ofReal, hf.nonneg]

/-- Almost surely all observations are in (0,1]. -/
theorem UnitDensity.ae_mem (hf : UnitDensity f f') (n : ℕ) :
    ∀ᵐ X ∂sampleLaw f n, ∀ i, X i ∈ Ioc (0:ℝ) 1 := by
  have := hf.isProbability
  refine ae_all_iff.mpr fun i => ?_
  have h1 : ∀ᵐ x ∂(volume.withDensity fun x => ENNReal.ofReal (f x)), x ∈ Ioc (0:ℝ) 1 := by
    rw [ae_withDensity_iff hf.measurable.ennreal_ofReal]
    have : ∀ᵐ x : ℝ, x ≠ 0 := by simp [ae_iff]
    filter_upwards [this] with x h0 hx
    by_contra hc
    refine hx ?_
    rw [hf.outside x fun h => hc ⟨lt_of_le_of_ne h.1 (Ne.symm h0), h.2⟩, ENNReal.ofReal_zero]
  exact (Measure.quasiMeasurePreserving_eval (fun _ : Fin n => volume.withDensity
    fun x => ENNReal.ofReal (f x)) i).ae h1

/-- Cells outside [0,1] carry no mass. -/
theorem cell_outside (hm : 0 < m) {j : ℤ} (hj : ∀ i ∈ Finset.range m, (i:ℤ) ≠ j) {x : ℝ}
    (hx : x ∈ cell (1 / m) 0 j) : x ∉ Ioc (0:ℝ) 1 := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  rintro ⟨h0, h1⟩
  obtain ⟨h2, h3⟩ := hx
  rw [zero_add, mul_one_div] at h2 h3
  rw [div_lt_iff₀ hm'] at h2
  rw [le_div_iff₀ hm'] at h3
  have h4 : (0:ℝ) < (j:ℝ) + 1 := by nlinarith
  have h5 : (j:ℝ) < m := by nlinarith
  have h4' : 0 < j + 1 := by exact_mod_cast h4
  have h5' : j < m := by exact_mod_cast h5
  exact hj j.toNat (Finset.mem_range.mpr (by omega)) (by omega)

theorem UnitDensity.ae_cell_outside (hf : UnitDensity f f') (hm : 0 < m) {j : ℤ}
    (hj : ∀ i ∈ Finset.range m, (i:ℤ) ≠ j) : ∀ᵐ x, x ∈ cell (1 / m) 0 j → f x = 0 := by
  have : ∀ᵐ x : ℝ, x ≠ 0 := by simp [ae_iff]
  filter_upwards [this] with x h0 hx
  exact hf.outside x fun h => cell_outside hm hj hx ⟨lt_of_le_of_ne h.1 (Ne.symm h0), h.2⟩

theorem mass_outside (hf : UnitDensity f f') (hm : 0 < m) {j : ℤ}
    (hj : ∀ i ∈ Finset.range m, (i:ℤ) ≠ j) : mass f (1 / m) 0 j = 0 := by
  rw [mass, setIntegral_congr_ae (g := fun _ => 0) (measurableSet_cell _ _ _)
    (hf.ae_cell_outside hm hj), integral_zero]

/-- A sum over all cells is a sum over the m bins. -/
theorem hasSum_bins {u : ℤ → ℝ} {S : ℝ} (hu : HasSum u S)
    (h0 : ∀ j : ℤ, (∀ i ∈ Finset.range m, (i:ℤ) ≠ j) → u j = 0) :
    S = ∑ j ∈ Finset.range m, u (j:ℤ) := by
  have h1 : HasSum u (∑ j ∈ (Finset.range m).map Nat.castEmbedding, u j) :=
    hasSum_sum_of_ne_finset_zero fun j hj => h0 j fun i hi he =>
      hj (Finset.mem_map.mpr ⟨i, hi, he⟩)
  rw [hu.unique h1, Finset.sum_map]
  rfl

theorem pr_eq (f : ℝ → ℝ) (m j : ℕ) : pr f m j = ∫ x in ucell m j, f x := rfl

theorem UnitDensity.pr_nonneg (hf : UnitDensity f f') (m j : ℕ) : 0 ≤ pr f m j :=
  mass_nonneg hf.nonneg _

theorem UnitDensity.sum_pr (hf : UnitDensity f f') (hm : 0 < m) :
    ∑ j ∈ Finset.range m, pr f m j = 1 := by
  rw [← hf.mass_one]
  exact (hasSum_bins (hasSum_mass (h := 1 / (m:ℝ)) (a := 0) (by positivity) hf.integrable)
    fun j hj => mass_outside hf hm hj).symm

theorem UnitDensity.pr_le (hf : UnitDensity f f') (hm : 0 < m) {F : ℝ} (hF : ∀ x, f x ≤ F)
    (j : ℕ) : pr f m j ≤ F / m := by
  calc _ ≤ ∫ _ in ucell m j, F := setIntegral_mono hf.integrable.integrableOn
        (integrableOn_const (volume_ucell_ne m j)) hF
    _ = _ := by rw [setIntegral_const, volume_ucell hm, smul_eq_mul]; ring

/-- The bias is a sum over the m bins. -/
theorem bias_eq_bins (hf : UnitDensity f f') (hm : 0 < m) :
    bias f (1 / m) 0 = ∑ j ∈ Finset.range m, ∫ x in ucell m j, (f x - m * pr f m j) ^ 2 := by
  have hh : (0:ℝ) < 1 / m := by positivity
  have e (j : ℤ) : ∫ x in cell (1 / (m:ℝ)) 0 j, (f x - avg f (1 / m) 0 x) ^ 2 =
      ∫ x in cell (1 / (m:ℝ)) 0 j, (f x - m * mass f (1 / m) 0 j) ^ 2 := by
    simp only [avg]
    rw [setIntegral_step hh fun j x => (f x - mass f (1 / m) 0 j / (1 / m)) ^ 2]
    congr 1; ext x; rw [div_div_eq_mul_div, div_one, mul_comm]
  have h1 := hasSum_cells (h := 1 / (m:ℝ)) (a := 0) hh
    (hf.memLp.sub (memLp_avg (a := 0) hh hf.memLp)).integrable_sq
  refine (hasSum_bins h1 fun j hj => ?_).trans (Finset.sum_congr rfl fun j _ => e j)
  refine (e j).trans ?_
  rw [mass_outside hf hm hj, setIntegral_congr_ae (g := fun _ => 0) (measurableSet_cell _ _ _) ?_,
    integral_zero]
  filter_upwards [hf.ae_cell_outside hm hj] with x hx h2
  rw [hx h2]; simp

end OracleCount.RegularSecond
