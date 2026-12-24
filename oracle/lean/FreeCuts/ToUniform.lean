module

public import FreeCuts.Exists
public import FreeCuts.Interface

/-!
# The uniform scale

If `X` has density `f` and distribution function `F`, then `F(X)` is uniform on [0,1].
-/

open MeasureTheory Set Filter Topology
noncomputable section
@[expose] public section
namespace FreeCuts

variable {n : ℕ} {f : ℝ → ℝ}

/-- The distribution function of the density `f`. -/
def cdf (f : ℝ → ℝ) (t : ℝ) : ℝ := ∫ x in (0 : ℝ)..t, f x

/-- One observation with density `f`. -/
def law (f : ℝ → ℝ) : Measure ℝ := volume.withDensity fun x => ENNReal.ofReal (f x)

theorem law_apply (hf : IsDensity f) {s : Set ℝ} (hs : MeasurableSet s) :
    law f s = ENNReal.ofReal (∫ x in s, f x) := by
  rw [law, withDensity_apply _ hs, ofReal_integral_eq_lintegral_ofReal hf.integrable.integrableOn
    (Eventually.of_forall hf.nonneg)]

theorem integral_all (hf : IsDensity f) : ∫ x, f x = 1 := by
  rw [← hf.total, intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc,
    setIntegral_eq_integral_of_forall_compl_eq_zero hf.outside]

theorem law_prob (hf : IsDensity f) : IsProbabilityMeasure (law f) :=
  ⟨by rw [law_apply hf .univ, setIntegral_univ, integral_all hf, ENNReal.ofReal_one]⟩

theorem cdf_mono (hf : IsDensity f) : Monotone (cdf f) := fun a b h => by
  have := integral_eq_cdf hf a b
  have h2 := intervalIntegral.integral_nonneg (μ := volume) h fun x _ => hf.nonneg x
  unfold cdf; linarith

theorem cdf_zero : cdf f 0 = 0 := intervalIntegral.integral_same

theorem cdf_one (hf : IsDensity f) : cdf f 1 = 1 := hf.total

theorem law_Iic (hf : IsDensity f) (t : ℝ) (ht : 0 ≤ t) :
    law f (Iic t) = ENNReal.ofReal (cdf f t) := by
  rw [law_apply hf measurableSet_Iic, cdf, intervalIntegral.integral_of_le ht]
  congr 1
  rw [← Iio_union_Icc_eq_Iic ht, setIntegral_union _ measurableSet_Icc hf.integrable.integrableOn
    hf.integrable.integrableOn, integral_Icc_eq_integral_Ioc,
    setIntegral_eq_zero_of_forall_eq_zero, zero_add]
  · exact fun x hx => hf.outside x fun h => absurd h.1 (not_le.2 hx)
  · exact Set.disjoint_left.2 fun x h1 h2 => absurd h2.1 (not_le.2 h1)

theorem law_compl (hf : IsDensity f) : law f (Icc 0 1)ᶜ = 0 := by
  rw [law_apply hf measurableSet_Icc.compl, setIntegral_eq_zero_of_forall_eq_zero hf.outside]
  simp

/-- `F(X)` is uniform. -/
theorem law_map_cdf (hf : IsDensity f) :
    (law f).map (cdf f) = volume.restrict (Icc (0 : ℝ) 1) := by
  have := law_prob hf
  have hm : Measurable (cdf f) := (continuous_cdf hf).measurable
  have : IsProbabilityMeasure ((law f).map (cdf f)) := 
    ⟨by rw [Measure.map_apply hm .univ, preimage_univ, measure_univ]⟩
  have : IsFiniteMeasure (volume.restrict (Icc (0 : ℝ) 1)) := ⟨by simp⟩
  refine Measure.ext_of_Iic _ _ fun u => ?_
  rw [Measure.map_apply hm measurableSet_Iic, Measure.restrict_apply measurableSet_Iic]
  have hae : ∀ᵐ x ∂law f, x ∈ Icc (0 : ℝ) 1 := by
    rw [ae_iff]; exact law_compl hf
  have hcI : ∀ x ∈ Icc (0 : ℝ) 1, cdf f x ∈ Icc (0 : ℝ) 1 := fun x hx =>
    ⟨cdf_zero (f := f) ▸ cdf_mono hf hx.1, cdf_one hf ▸ cdf_mono hf hx.2⟩
  rcases lt_or_ge u 0 with h0 | h0
  · have e1 : Iic u ∩ Icc (0 : ℝ) 1 = ∅ := by
      ext x; simp only [mem_inter_iff, mem_Iic, mem_Icc, mem_empty_iff_false, iff_false]
      rintro ⟨h1, h2, _⟩; linarith
    rw [e1, measure_empty]
    refine measure_mono_null (t := (Icc (0 : ℝ) 1)ᶜ) (fun x hx => fun hxI => ?_) (law_compl hf)
    have h1 : cdf f x ≤ u := hx
    linarith [(hcI x hxI).1]
  rcases le_or_gt 1 u with h1 | h1
  · have e1 : Iic u ∩ Icc (0 : ℝ) 1 = Icc 0 1 := inter_eq_right.2 fun x hx => hx.2.trans h1
    rw [e1, Real.volume_Icc]
    have : cdf f ⁻¹' Iic u =ᵐ[law f] univ := by
      filter_upwards [hae] with x hx
      exact iff_of_true ((hcI x hx).2.trans h1) trivial
    rw [measure_congr this, measure_univ]; simp
  · -- the last place with `F = u`
    have hc := (continuous_cdf hf).continuousOn (s := Icc 0 1)
    let S := Icc (0 : ℝ) 1 ∩ cdf f ⁻¹' Iic u
    have hS : IsCompact S :=
      isCompact_Icc.inter_right (isClosed_Iic.preimage (continuous_cdf hf))
    have hne : S.Nonempty := ⟨0, by simp, by simpa [cdf_zero] using h0⟩
    have hs := hS.sSup_mem hne
    set s := sSup S
    have hsu : cdf f s = u := by
      refine le_antisymm hs.2 ?_
      by_contra hlt
      rw [not_le] at hlt
      obtain ⟨y, hy, hyu⟩ := intermediate_value_Icc hs.1.2 ((continuous_cdf hf).continuousOn)
        (show u ∈ Icc (cdf f s) (cdf f 1) from ⟨hlt.le, by rw [cdf_one hf]; exact h1.le⟩)
      have hyS : y ∈ S := ⟨⟨hs.1.1.trans hy.1, hy.2⟩, hyu.le⟩
      have : y = s := le_antisymm (le_csSup hS.bddAbove hyS) hy.1
      rw [this] at hyu; exact hlt.ne hyu
    have : cdf f ⁻¹' Iic u =ᵐ[law f] Iic s := by
      filter_upwards [hae] with x hx
      refine ⟨fun h => le_csSup hS.bddAbove ⟨hx, h⟩, fun h => ?_⟩
      exact (cdf_mono hf h).trans hsu.le
    rw [measure_congr this, law_Iic hf s hs.1.1, hsu]
    have e1 : Iic u ∩ Icc (0 : ℝ) 1 = Icc 0 u := by
      ext x; simp only [mem_inter_iff, mem_Iic, mem_Icc]
      constructor
      · rintro ⟨h1, h2, _⟩; exact ⟨h2, h1⟩
      · rintro ⟨h2, h3⟩; exact ⟨h3, h2, h3.trans h1.le⟩
    rw [e1, Real.volume_Icc, sub_zero]

/-- The sample on the uniform scale is a uniform sample. -/
theorem sampleLaw_map_cdf (hf : IsDensity f) (n : ℕ) :
    (sampleLaw f n).map (fun X i => cdf f (X i)) = unif n := by
  have := law_prob hf
  have hm : Measurable (cdf f) := (continuous_cdf hf).measurable
  have : IsFiniteMeasure (volume.restrict (Icc (0 : ℝ) 1)) := ⟨by simp⟩
  have h : ∀ _ : Fin n, SigmaFinite ((law f).map (cdf f)) := fun _ => by
    rw [law_map_cdf hf]; infer_instance
  change (Measure.pi fun _ : Fin n => law f).map _ = _
  rw [Measure.pi_map_pi (μ := fun _ : Fin n => law f) (f := fun _ => cdf f)
    (fun _ => hm.aemeasurable)]
  simp only [law_map_cdf hf, unif]

/-- Lower bounds for uniform samples carry over. No measurability is needed. -/
theorem le_lintegral_sample (hf : IsDensity f) (g : (Fin n → ℝ) → ENNReal) :
    ∫⁻ U, g U ∂unif n ≤ ∫⁻ X, g (fun i => cdf f (X i)) ∂sampleLaw f n := by
  have hm : Measurable fun (X : Fin n → ℝ) i => cdf f (X i) :=
    Measurable.of_eval fun i =>
      Measurable.comp (g := cdf f) (continuous_cdf hf).measurable (measurable_pi_apply i)
  rw [← sampleLaw_map_cdf hf n]
  exact lintegral_map_le _ hm.aemeasurable

/-- Almost surely every observation avoids a given null set. -/
theorem ae_sample (hf : IsDensity f) {p : ℝ → Prop} (h : ∀ᵐ x ∂law f, p x) :
    ∀ᵐ X ∂sampleLaw f n, ∀ i, p (X i) := by
  have := law_prob hf
  change ∀ᵐ X ∂Measure.pi fun _ : Fin n => law f, _
  rw [ae_all_iff]
  exact fun i => (Measure.quasiMeasurePreserving_eval (fun _ : Fin n => law f) i).ae h

end FreeCuts
