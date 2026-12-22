module

public import H1Counts.Local
public import TailCounts.Chains

/-! A sample from f on the line is moved to a sample from a density φ on [0,1] by the increasing map
that matches the two distribution functions. -/

open MeasureTheory Set Filter
open scoped Classical Topology ENNReal
noncomputable section
@[expose] public section
namespace OracleCount
variable {f φ γ : ℝ → ℝ} {x y s : ℝ} {n : ℕ}

/-- The distribution function on the line. -/
def lineCDF (f : ℝ → ℝ) (x : ℝ) : ℝ := ∫ t in Iic x, f t

theorem lineCDF_sub (hf : SquareDensity f) (x y : ℝ) : lineCDF f y - lineCDF f x = ∫ t in x..y, f t :=
  intervalIntegral.integral_Iic_sub_Iic hf.integrable.integrableOn hf.integrable.integrableOn

theorem lineCDF_mono (hf : SquareDensity f) : Monotone (lineCDF f) := fun x y hxy => sub_nonneg.mp (by
  rw [lineCDF_sub hf]; exact intervalIntegral.integral_nonneg_of_forall hxy hf.nonneg)

theorem lineCDF_cont (hf : SquareDensity f) : Continuous (lineCDF f) := by
  have h : lineCDF f = fun x => lineCDF f 0 + ∫ t in (0:ℝ)..x, f t := funext fun x => by
    rw [← lineCDF_sub hf]; ring
  rw [h]
  exact continuous_const.add (intervalIntegral.continuous_primitive
    (fun _ _ => hf.integrable.intervalIntegrable) 0)

theorem lineCDF_mem (hf : SquareDensity f) (x : ℝ) : lineCDF f x ∈ Icc (0:ℝ) 1 := by
  refine ⟨setIntegral_nonneg measurableSet_Iic fun t _ => hf.nonneg t, ?_⟩
  rw [← hf.total]
  exact setIntegral_le_integral hf.integrable (ae_of_all _ hf.nonneg)

theorem lineCDF_lt (hf : SquareDensity f) (hc : Continuous f) (hxy : x < y) (hp : 0 < f x ∨ 0 < f y) :
    lineCDF f x < lineCDF f y := by
  rw [← sub_pos, lineCDF_sub hf]
  refine intervalIntegral.integral_pos hxy hc.continuousOn (fun t _ => hf.nonneg t) ?_
  rcases hp with h | h
  · exact ⟨x, ⟨le_rfl, hxy.le⟩, h⟩
  · exact ⟨y, ⟨hxy.le, le_rfl⟩, h⟩

theorem lineCDF_law (hf : SquareDensity f) (x : ℝ) : tailLaw f (Iic x) = ENNReal.ofReal (lineCDF f x) := by
  have := hf.prob
  rw [← ENNReal.ofReal_toReal (measure_ne_top (tailLaw f) (Iic x)), ← measureReal_def,
    hf.law_real measurableSet_Iic]; rfl

/-- The distribution function of an observation is uniform. -/
theorem lineCDF_uniform (hf : SquareDensity f) (hs : 0 < s) (hs1 : s < 1) :
    tailLaw f {x | lineCDF f x ≤ s} = ENNReal.ofReal s := by
  have hc := lineCDF_cont hf
  have hcu : Continuous fun x => ∫ t in (0:ℝ)..x, f t := intervalIntegral.continuous_primitive
    (fun _ _ => hf.integrable.intervalIntegrable) 0
  have lo : ∃ a, lineCDF f a ≤ s := by
    have h1 := intervalIntegral_tendsto_integral_Iic 0 hf.integrable.integrableOn tendsto_id
    have h2 : lineCDF f 0 - s < ∫ t in Iic (0:ℝ), f t := by change _ < lineCDF f 0; linarith
    obtain ⟨a, ha⟩ := (h1.eventually (lt_mem_nhds h2)).exists
    refine ⟨a, ?_⟩
    have h3 := lineCDF_sub hf a 0
    simp only [id] at ha
    linarith
  have hi : ∃ b, s ≤ lineCDF f b := by
    have h1 := intervalIntegral_tendsto_integral_Ioi 0 hf.integrable.integrableOn tendsto_id
    have h0 := intervalIntegral.integral_Iic_add_Ioi (b := 0) (μ := volume)
      hf.integrable.integrableOn hf.integrable.integrableOn
    rw [hf.total] at h0
    have h2 : s - lineCDF f 0 < ∫ t in Ioi (0:ℝ), f t := by
      have : lineCDF f 0 = ∫ t in Iic (0:ℝ), f t := rfl
      linarith
    obtain ⟨b, hb⟩ := (h1.eventually (lt_mem_nhds h2)).exists
    refine ⟨b, ?_⟩
    have h3 := lineCDF_sub hf 0 b
    simp only [id] at hb
    linarith
  obtain ⟨x₀, hx₀⟩ := mem_range_of_exists_le_of_exists_ge hc lo hi
  obtain ⟨b, hb⟩ : ∃ b, s < lineCDF f b := by
    have h1 := intervalIntegral_tendsto_integral_Ioi 0 hf.integrable.integrableOn tendsto_id
    have h0 := intervalIntegral.integral_Iic_add_Ioi (b := 0) (μ := volume)
      hf.integrable.integrableOn hf.integrable.integrableOn
    rw [hf.total] at h0
    have h2 : s - lineCDF f 0 < ∫ t in Ioi (0:ℝ), f t := by
      have : lineCDF f 0 = ∫ t in Iic (0:ℝ), f t := rfl
      linarith
    obtain ⟨b, hb⟩ := (h1.eventually (lt_mem_nhds h2)).exists
    refine ⟨b, ?_⟩
    have h3 := lineCDF_sub hf 0 b
    simp only [id] at hb
    linarith
  let E := {x | lineCDF f x ≤ s}
  have hE : IsClosed E := isClosed_le hc continuous_const
  have hbd : BddAbove E := ⟨b, fun x hx => not_lt.mp fun h =>
    (hb.trans_le (lineCDF_mono hf h.le)).not_ge hx⟩
  have hne : E.Nonempty := ⟨x₀, hx₀.le⟩
  have hmem := hE.csSup_mem hne hbd
  have heq : E = Iic (sSup E) := Subset.antisymm (fun x hx => le_csSup hbd hx)
    fun x hx => (lineCDF_mono hf hx).trans hmem
  have hval : lineCDF f (sSup E) = s := le_antisymm hmem
    (hx₀ ▸ lineCDF_mono hf (le_csSup hbd hx₀.le))
  change tailLaw f E = _
  rw [heq, lineCDF_law hf, hval]

theorem Dens.prim_strict (hD : Dens φ γ) (hp : ∀ y ∈ Ioo (0:ℝ) 1, 0 < φ y) :
    StrictMonoOn (prim φ) (Icc 0 1) := by
  intro x hx y hy hxy
  have hm : (x+y)/2 ∈ Ioo (0:ℝ) 1 := ⟨by linarith [hx.1], by linarith [hy.2]⟩
  exact (hD.prim_lt (show x < (x+y)/2 by linarith) (.inr (hp _ hm))).trans
    (hD.prim_lt (show (x+y)/2 < y by linarith) (.inl (hp _ hm)))

/-- The increasing map that carries the law of f to the law of φ. -/
theorem exists_transport (hf : SquareDensity f) (hD : Dens φ γ) (hp : ∀ y ∈ Ioo (0:ℝ) 1, 0 < φ y) :
    ∃ M : ℝ → ℝ, Measurable M ∧ (∀ x, M x ∈ Icc (0:ℝ) 1) ∧ (∀ x, prim φ (M x) = lineCDF f x) ∧
      (tailLaw f).map M = densLaw φ := by
  have := hf.prob
  have := hD.prob
  have hst := hD.prim_strict hp
  have hex (x : ℝ) : ∃ y ∈ Icc (0:ℝ) 1, prim φ y = lineCDF f x := by
    have := lineCDF_mem hf x
    rw [← hD.image] at this
    exact this
  choose M hM hMe using hex
  have hmono : Monotone M := fun x y hxy => by
    rw [← hst.le_iff_le (hM x) (hM y), hMe, hMe]; exact lineCDF_mono hf hxy
  refine ⟨M, hmono.measurable, hM, hMe, ?_⟩
  have : IsProbabilityMeasure ((tailLaw f).map M) :=
    ⟨by rw [Measure.map_apply hmono.measurable MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hlaw (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : densLaw φ (Iic t) = ENNReal.ofReal (prim φ t) := by
    rw [densLaw, withDensity_apply _ measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
      show Iic t ∩ Ioc 0 1 = Ioc 0 t by ext x; simp only [mem_inter_iff, mem_Iic, mem_Ioc]; constructor
                                        · rintro ⟨h1, h2, h3⟩; exact ⟨h2, h1⟩
                                        · rintro ⟨h1, h2⟩; exact ⟨h2, h1, h2.trans ht.2⟩,
      prim, intervalIntegral.integral_of_le ht.1,
      ofReal_integral_eq_lintegral_ofReal ((hD.cont.integrableOn_Icc).mono_set Ioc_subset_Icc_self)
        (ae_of_all _ hD.nonneg)]
  refine Measure.ext_of_Iic _ _ fun t => ?_
  rw [Measure.map_apply hmono.measurable measurableSet_Iic]
  have hset (ht : t ∈ Icc (0:ℝ) 1) : M ⁻¹' Iic t = {x | lineCDF f x ≤ prim φ t} := by
    ext x
    rw [mem_preimage, mem_Iic, mem_ofPred_eq, ← hMe x, hst.le_iff_le (hM x) ht]
  rcases lt_or_ge t 0 with h0 | h0
  · have e1 : M ⁻¹' Iic t = ∅ := by
      ext x; simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, not_le]
      exact h0.trans_le (hM x).1
    have e2 : densLaw φ (Iic t) ≤ densLaw φ (Iic 0) := measure_mono (Iic_subset_Iic.mpr h0.le)
    rw [hlaw 0 ⟨le_rfl, zero_le_one⟩, prim_zero, ENNReal.ofReal_zero] at e2
    rw [e1, measure_empty, le_antisymm e2 zero_le]
  rcases lt_or_ge t 1 with h1 | h1
  · have ht : t ∈ Icc (0:ℝ) 1 := ⟨h0, h1.le⟩
    rw [hset ht, hlaw t ht]
    have g1 : prim φ t < 1 := by
      rw [← hD.prim_one]; exact hst ht ⟨zero_le_one, le_rfl⟩ h1
    rcases h0.eq_or_lt with h2 | h2
    · subst h2
      rw [prim_zero, ENNReal.ofReal_zero]
      refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) zero_le
      rw [zero_add]
      let e : ℝ := min ε (1/2)
      have he : 0 < e := lt_min (by exact_mod_cast hε) (by norm_num)
      calc _ ≤ tailLaw f {x | lineCDF f x ≤ e} := measure_mono fun x hx => le_trans hx he.le
        _ = ENNReal.ofReal e := lineCDF_uniform hf he ((min_le_right _ _).trans_lt (by norm_num))
        _ ≤ ε := by rw [← ENNReal.ofReal_coe_nnreal]; exact ENNReal.ofReal_le_ofReal (min_le_left _ _)
    · refine lineCDF_uniform hf ?_ g1
      rw [← prim_zero (f := φ)]; exact hst ⟨le_rfl, zero_le_one⟩ ht h2
  · have e1 : M ⁻¹' Iic t = univ := by
      ext x; simp only [mem_preimage, mem_Iic, mem_univ, iff_true]; exact (hM x).2.trans h1
    have e2 : densLaw φ (Iic 1) ≤ densLaw φ (Iic t) := measure_mono (Iic_subset_Iic.mpr h1)
    rw [hlaw 1 ⟨zero_le_one, le_rfl⟩, hD.prim_one, ENNReal.ofReal_one] at e2
    rw [e1, measure_univ, le_antisymm prob_le_one e2]

/-- The whole sample. -/
theorem transport_sample (hf : SquareDensity f) {M : ℝ → ℝ} (hM : Measurable M)
    (h : (tailLaw f).map M = densLaw φ) (hD : Dens φ γ) (n : ℕ) :
    (sampleLaw n (tailLaw f)).map (fun X i => M (X i)) = iidLaw (densLaw φ) n := by
  have := hf.prob
  have := hD.prob
  have : SigmaFinite ((tailLaw f).map M) := by rw [h]; infer_instance
  rw [sampleLaw, Measure.pi_map_pi (f := fun _ => M) (fun _ => hM.aemeasurable)]
  simp_rw [h]; rfl

end OracleCount
