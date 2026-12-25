module

public import JumpRisk.Measurable
public import SharpRisk.Errors

/-! # Bounded densities and their law

`BDens f M`: a measurable density on [0,1] with values in [0, M] on the line. No continuity is
assumed. The distribution function maps a sample from f to a uniform sample, and almost surely it
keeps the order between observations and all other points. So every count error of f is one of the
uniform density, and the moment bounds for continuous densities carry over. -/

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.JumpRisk
open GeneralPilot SharpRisk

/-- A bounded measurable density on [0,1], extended to the line. -/
structure BDens (f : ℝ → ℝ) (M : ℝ) : Prop where
  meas : Measurable f
  nonneg : ∀ x, 0 ≤ f x
  le : ∀ x, f x ≤ M
  mass : ∫ x in (0:ℝ)..1, f x = 1

variable {f : ℝ → ℝ} {M : ℝ} {n : ℕ} {l r x : ℝ}

namespace BDens
variable (h : BDens f M)
include h

theorem M_nonneg : 0 ≤ M := (h.nonneg 0).trans (h.le 0)

theorem int (a b : ℝ) : IntervalIntegrable f volume a b :=
  (intervalIntegrable_const (c := M)).mono_fun h.meas.aestronglyMeasurable
    (ae_of_all _ fun x => by
      simp only [Real.norm_of_nonneg (h.nonneg x), Real.norm_of_nonneg h.M_nonneg]
      exact h.le x)

theorem prim_sub (x y : ℝ) : prim f y - prim f x = ∫ t in x..y, f t :=
  intervalIntegral.integral_interval_sub_left (h.int _ _) (h.int _ _)

theorem mono : Monotone (prim f) := fun x y hxy => sub_nonneg.mp (by
  rw [h.prim_sub]; exact intervalIntegral.integral_nonneg_of_forall hxy h.nonneg)

theorem mass_le (hlr : l ≤ r) : prim f r - prim f l ≤ M * (r-l) := by
  rw [h.prim_sub]
  have := intervalIntegral.integral_mono_on (μ := volume) hlr (h.int _ _)
    intervalIntegrable_const fun x _ => h.le x
  rw [intervalIntegral.integral_const, smul_eq_mul] at this
  linarith

theorem prim_one : prim f 1 = 1 := h.mass

theorem cont : Continuous (prim f) := by
  refine intervalIntegral.continuous_primitive (fun a b => h.int a b) 0

/-- The mass of a set of points between 0 and c. -/
theorem law_Ioc {c : ℝ} (h0 : 0 ≤ c) (h1 : c ≤ 1) :
    densLaw f (Ioc 0 c) = ENNReal.ofReal (prim f c) := by
  rw [densLaw, withDensity_apply _ measurableSet_Ioc,
    Measure.restrict_restrict_of_subset (Ioc_subset_Ioc_right h1),
    ← ofReal_integral_eq_lintegral_ofReal (h.int 0 c).1 (ae_of_all _ h.nonneg),
    ← intervalIntegral.integral_of_le h0]
  rfl

omit h in
theorem ae_mem : ∀ᵐ x ∂densLaw f, x ∈ Ioc (0:ℝ) 1 :=
  (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioc)

theorem prob : IsProbabilityMeasure (densLaw f) where
  measure_univ := by
    have h1 : (univ : Set ℝ) =ᵐ[densLaw f] Ioc 0 1 :=
      (eventuallyEqSet_univ.mpr ae_mem).symm
    rw [measure_congr h1, h.law_Ioc zero_le_one le_rfl, h.prim_one, ENNReal.ofReal_one]

/-- The distribution function of an observation is uniform. -/
theorem map : (densLaw f).map (prim f) = uniformTime := by
  have := h.prob
  have hm := h.cont.measurable
  refine Measure.ext_of_Iic _ _ fun t => ?_
  rw [Measure.map_apply hm measurableSet_Iic, uniformTime,
    Measure.restrict_apply measurableSet_Iic]
  rcases lt_or_ge t 0 with ht | ht
  · have e1 : prim f ⁻¹' Iic t =ᵐ[densLaw f] (∅ : Set ℝ) := by
      refine eventuallyEqSet_empty.mpr (ae_mem.mono fun x hx hxt => ?_)
      have := h.mono hx.1.le
      rw [prim_zero] at this
      exact ht.not_ge (this.trans hxt)
    have e2 : Iic t ∩ Ioc 0 1 = (∅ : Set ℝ) := by
      ext x; simp only [mem_inter_iff, mem_Iic, mem_Ioc, mem_empty_iff_false, iff_false]
      intro hx; linarith [hx.1, hx.2.1]
    rw [measure_congr e1, e2]; simp
  have hs : IsCompact (Icc (0:ℝ) 1 ∩ prim f ⁻¹' Iic t) :=
    isCompact_Icc.inter_right (isClosed_Iic.preimage h.cont)
  obtain ⟨c, ⟨hc, hct⟩, hmax⟩ := hs.exists_isGreatest
    ⟨0, ⟨le_rfl, zero_le_one⟩, by simpa [prim_zero] using ht⟩
  have hct : prim f c ≤ t := hct
  have e1 : prim f ⁻¹' Iic t =ᵐ[densLaw f] Ioc 0 c := by
    refine eventuallyEqSet_iff.mpr (ae_mem.mono fun x hx => ⟨fun hxt => ⟨hx.1, ?_⟩, fun hxc => ?_⟩)
    · exact hmax ⟨Ioc_subset_Icc_self hx, hxt⟩
    · exact (h.mono hxc.2).trans hct
  have e2 : Iic t ∩ Ioc 0 1 = Ioc 0 (min t 1) := by
    ext x; simp only [mem_inter_iff, mem_Iic, mem_Ioc, le_min_iff]; tauto
  rw [measure_congr e1, h.law_Ioc hc.1 hc.2, e2, Real.volume_Ioc, sub_zero]
  congr 1
  refine le_antisymm (le_min hct ((h.mono hc.2).trans_eq h.prim_one)) ?_
  obtain ⟨d, hd, hdt⟩ := intermediate_value_Icc hc.2 h.cont.continuousOn
    (show min (max t (prim f c)) 1 ∈ Icc (prim f c) (prim f 1) from
      ⟨le_min (le_max_right _ _) ((h.mono hc.2).trans_eq h.prim_one),
        (min_le_right _ _).trans_eq h.prim_one.symm⟩)
  rw [max_eq_left hct] at hdt
  have h1 : d ≤ c := hmax ⟨⟨hc.1.trans hd.1, hd.2⟩, hdt.trans_le (min_le_left _ _)⟩
  exact hdt.symm.trans_le (h.mono h1)

/-- An observation keeps its order to all points under the distribution function. -/
theorem ae_lt_iff : ∀ᵐ x ∂densLaw f, ∀ y, x < y ↔ prim f x < prim f y := by
  have h1 : ∀ᵐ x ∂densLaw f, ∀ q : ℚ, prim f x ≠ prim f q := by
    refine ae_all_iff.mpr fun q => ?_
    have h2 : ∀ᵐ u ∂uniformTime, u ≠ prim f q := ae_restrict_of_ae (Measure.ae_ne volume _)
    rw [← h.map] at h2
    exact ae_of_ae_map h.cont.measurable.aemeasurable h2
  filter_upwards [h1] with x hx y
  refine ⟨fun hxy => ?_, fun hF => lt_of_not_ge fun hyx => hF.not_ge (h.mono hyx)⟩
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hxy
  exact ((h.mono hq1.le).lt_of_ne (hx q)).trans_le (h.mono hq2.le)

end BDens

/-! ### The uniform density -/

/-- The uniform density. -/
theorem uniDens : Dens (fun _ => 1) (fun _ => 0) :=
  ⟨continuous_const, fun _ => zero_le_one, fun _ _ => intervalIntegrable_const,
    fun _ _ => by simp, fun _ _ => by simp, by simp⟩

theorem prim_uni (x : ℝ) : prim (fun _ => 1) x = x := by simp [prim]

theorem law_uni : densLaw (fun _ => 1) = uniformTime := by
  simp only [densLaw, ENNReal.ofReal_one, uniformTime]
  exact withDensity_one

namespace BDens
variable (h : BDens f M)
include h

/-- The transform to a uniform sample preserves the laws. -/
theorem unif (n : ℕ) : MeasurePreserving (fun (X : Fin n → ℝ) i => prim f (X i))
    (iidLaw (densLaw f) n) (iidLaw (densLaw fun _ => 1) n) := by
  have := h.prob
  refine ⟨Measurable.of_eval fun i => h.cont.measurable.comp (measurable_pi_apply i), ?_⟩
  rw [iidLaw, Measure.pi_map_pi (f := fun _ => prim f)
    (fun _ => h.cont.measurable.aemeasurable), law_uni]
  simp_rw [h.map]; rfl

/-- Almost surely all count errors are count errors of the uniform sample. -/
theorem ae_massErr (n : ℕ) : ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ l r,
    massErr f X l r = massErr (fun _ => 1) (fun i => prim f (X i)) (prim f l) (prim f r) := by
  have := h.prob
  have h1 : ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ i, ∀ y, X i < y ↔ prim f (X i) < prim f y :=
    ae_all_iff.mpr fun i => (measurePreserving_eval (fun _ : Fin n => densLaw f) i
      ).quasiMeasurePreserving.ae h.ae_lt_iff
  filter_upwards [h1] with X hX l r
  have h2 (i : Fin n) : l ≤ X i ↔ prim f l ≤ prim f (X i) := by
    rw [← not_lt, ← not_lt, hX i l]
  simp only [massErr, sampleMass, prim_uni, hX _ r, h2]

theorem ae_obs (n : ℕ) : ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ i, X i ∈ Ioc (0:ℝ) 1 := by
  have := h.prob
  exact ae_all_iff.mpr fun i => (measurePreserving_eval (fun _ : Fin n => densLaw f) i
    ).quasiMeasurePreserving.ae ae_mem

theorem prim_mem (hx : x ∈ Icc (0:ℝ) 1) : prim f x ∈ Icc (0:ℝ) 1 :=
  ⟨prim_zero.symm.trans_le (h.mono hx.1), (h.mono hx.2).trans_eq h.prim_one⟩

/-- Variance of a count error. -/
theorem mass_var (hn : 0 < n) (hl : 0 ≤ l) (hlr : l ≤ r) (hr : r ≤ 1) :
    Integrable (fun X => massErr f X l r ^ 2) (iidLaw (densLaw f) n) ∧
      (∫ X, massErr f X l r ^ 2 ∂iidLaw (densLaw f) n) ≤ (prim f r - prim f l)/n := by
  obtain ⟨h1, h2⟩ := uniDens.mass_var hn (h.prim_mem ⟨hl, hlr.trans hr⟩).1 (h.mono hlr)
    (h.prim_mem ⟨hl.trans hlr, hr⟩).2
  have hu := h.unif n
  have e : (fun X => massErr f X l r ^ 2) =ᵐ[iidLaw (densLaw f) n] (fun U : Fin n → ℝ =>
      massErr (fun _ => 1) U (prim f l) (prim f r) ^ 2) ∘ fun X i => prim f (X i) :=
    (h.ae_massErr n).mono fun X hX => by simp only [Function.comp, hX l r]
  refine ⟨(hu.integrable_comp_of_integrable h1).congr e.symm, ?_⟩
  rw [integral_congr_ae e]
  simp only [prim_uni] at h2
  refine le_of_eq_of_le ?_ h2
  rw [← hu.map_eq, integral_map hu.measurable.aemeasurable
    ((measurable_massErr_left _ n _ _).pow_const 2).aestronglyMeasurable]
  rfl

end BDens
end OracleCount.JumpRisk
