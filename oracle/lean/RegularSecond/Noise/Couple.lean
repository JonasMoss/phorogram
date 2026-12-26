module

public import RegularSecond.Noise.Bridge

/-! # The coupling with a normal vector

An event on the sample is at most as likely as an event for the Gaussian partial sums, if it forces
the latter for all sequences within C log n + x, up to a probability $Ce^{-cx}$. -/

open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Noise

variable {f f' : ℝ → ℝ} {n M : ℕ}

theorem h1Density (hf : UnitDensity f f') : H1Density f := by
  obtain ⟨v, C, h, hp⟩ := hf.slopeData
  have hsq : IntervalIntegrable (fun x => v x ^ 2) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact h.sq.integrable_sq.integrableOn
  obtain ⟨h1, h2⟩ := h1_iff.mpr ⟨v, h.intervalIntegrable 0 1, hsq, hp⟩
  exact ⟨h1, h2, fun x _ => hf.nonneg x, hf.mass⟩

theorem law_eq (hf : UnitDensity f f') (n : ℕ) : GeneralPilot.sampleLaw f n = sampleLaw f n := by
  have : densLaw f = volume.withDensity fun x => ENNReal.ofReal (f x) := by
    rw [densLaw, ← withDensity_indicator measurableSet_Ioc]
    refine withDensity_congr_ae ?_
    have h0 : ∀ᵐ x : ℝ, x ≠ 0 := by simp [ae_iff]
    filter_upwards [h0] with x hx
    by_cases h : x ∈ Ioc (0:ℝ) 1
    · rw [indicator_of_mem h]
    · rw [indicator_of_notMem h, hf.outside x fun h' => h ⟨lt_of_le_of_ne h'.1 (Ne.symm hx), h'.2⟩,
        ENNReal.ofReal_zero]
  rw [GeneralPilot.sampleLaw, iidLaw, this]; rfl

/-- The centred number of observations up to k/M. -/
def ecum (f : ℝ → ℝ) (M : ℕ) (X : Fin n → ℝ) (k : ℕ) : ℝ :=
  (∑ i, if X i ≤ (min k M : ℕ) / M then (1:ℝ) else 0) - n * cdfAt f M (min k M)

theorem cdfAt_eq (hf : UnitDensity f f') (hM : 0 < M) {k : ℕ} (hk : k ≤ M) :
    cdfAt f M k = prim (ext f) (k / M) := by
  have hM' : (0:ℝ) < M := by exact_mod_cast hM
  have hk1 : (k:ℝ) / M ≤ 1 := by rw [div_le_one hM']; exact_mod_cast hk
  have e : prim (ext f) (k / M) = ∫ x in (0:ℝ)..(k / M), f x := by
    refine intervalIntegral.integral_congr fun x hx => ext_eq ?_
    rw [uIcc_of_le (by positivity)] at hx
    exact ⟨hx.1, hx.2.trans hk1⟩
  rw [e, cdfAt]
  have h := intervalIntegral.sum_integral_adjacent_intervals (f := f) (μ := volume)
    (a := fun i : ℕ => (i:ℝ) / M) (n := k) fun i _ => hf.integrable.intervalIntegrable
  simp only [Nat.cast_zero, zero_div] at h
  rw [← h]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pr_eq, ucell_eq, intervalIntegral.integral_of_le (by gcongr; simp)]
  push_cast; rfl

theorem couple (hf : UnitDensity f f') : ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧ ∀ {n M : ℕ}, 0 < n → 0 < M →
    ∀ (x : ℝ), 0 ≤ x → ∀ (E : Set (Fin n → ℝ)) (S : Set (ℕ → ℝ)), MeasurableSet E →
    MeasurableSet S → (∀ X ∈ E, (∀ i, X i ∈ Ioc (0:ℝ) 1) → ∀ H : ℕ → ℝ,
      (∀ k, |ecum f M X k - H k| ≤ C * log n + x) → H ∈ S) →
    sampleLaw f n E ≤ ENNReal.ofReal (C * exp (-c * x)) + normalLaw (Fin M) (gcum f n M ⁻¹' S) := by
  obtain ⟨C, c, hC, hc, h⟩ := HaarRisk.exists_uniformKMT
  refine ⟨C, c, hC, hc, fun {n M} hn hM x hx E S hE hS hES => ?_⟩
  obtain ⟨Ω, _, μ, _, U, B, D, hU, hB, hD, hpos, hdiff, ht⟩ := h n hn
  have hH := h1Density hf
  have hM' : (0:ℝ) < M := by exact_mod_cast hM
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hX : MeasurePreserving (fun ω => HaarRisk.quantSample f (U ω)) μ (sampleLaw f n) := by
    rw [← law_eq hf]; exact (HaarRisk.quantSample_law hH n).comp hU
  have hHm : Measurable fun ω (k : ℕ) => √n * B (cdfAt f M (min k M)) ω :=
    Measurable.of_eval fun k => (hB.measurable _).const_mul _
  have hgm : Measurable (gcum f n M) := Measurable.of_eval fun k => by unfold gcum; fun_prop
  have hne : ∀ᵐ X ∂sampleLaw f n, ∀ (k : ℕ) (i : Fin n), X i ≠ ((min k M : ℕ) : ℝ) / M := by
    have := hf.isProbability
    refine ae_all_iff.mpr fun k => ae_all_iff.mpr fun i => ?_
    refine (Measure.quasiMeasurePreserving_eval (fun _ : Fin n => volume.withDensity
      fun x => ENNReal.ofReal (f x)) i).ae (p := fun y => y ≠ ((min k M : ℕ) : ℝ) / M) ?_
    exact (withDensity_absolutelyContinuous _ _).ae_le (compl_mem_ae_iff.mpr (measure_singleton _))
  rw [← hX.measure_preimage hE.nullMeasurableSet, ← Measure.map_apply hgm hS, ← gcum_law hf hM hB,
    Measure.map_apply hHm hS]
  have hbad : μ {ω | C * log n + x < D ω} ≤ ENNReal.ofReal (C * exp (-c * x)) := by
    rw [← ofReal_measureReal]; exact ENNReal.ofReal_le_ofReal (ht x hx)
  refine le_trans (measure_mono_ae ?_) ((measure_union_le _ _).trans (add_le_add_left hbad _))
  filter_upwards [hdiff, hU.quasiMeasurePreserving.ae (HaarRisk.uniformTime_mem n),
    hX.quasiMeasurePreserving.ae hne, hX.quasiMeasurePreserving.ae (hf.ae_mem n)]
    with ω h1 h2 h3 h4 hω
  by_cases hd : C * log n + x < D ω
  · exact .inl hd
  refine .inr (hES _ hω h4 _ fun k => ?_)
  have hk : min k M ≤ M := min_le_right _ _
  have hk1 : ((min k M : ℕ):ℝ) / M ∈ Icc (0:ℝ) 1 :=
    ⟨by positivity, by rw [div_le_one hM']; exact_mod_cast hk⟩
  have e1 := cdfAt_eq hf hM hk
  have hmem : cdfAt f M (min k M) ∈ Icc (0:ℝ) 1 := by
    rw [e1, ← hH.dens.prim_one, ← prim_zero (f := ext f)]
    exact ⟨hH.dens.mono hk1.1, hH.dens.mono hk1.2⟩
  have e2 := h1 _ hmem
  have e3 : ecum f M (HaarRisk.quantSample f (U ω)) k =
      n * (leftCDF (U ω) (cdfAt f M (min k M)) - cdfAt f M (min k M)) := by
    rw [e1, ← HaarRisk.quantSample_left hH h2 hk1, ← e1, ecum, leftCDF, mul_sub,
      mul_div_cancel₀ _ hn'.ne']
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    have := h3 k i
    simp only [le_iff_lt_or_eq, this, or_false]
  rw [e3]
  exact e2.trans (not_lt.mp hd)

end OracleCount.RegularSecond.Noise
