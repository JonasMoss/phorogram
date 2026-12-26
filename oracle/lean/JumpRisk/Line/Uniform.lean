module

public import JumpRisk.Line.Density

/-! # The distribution function on the line

The distribution function of an observation is uniform. Two laws are
equal if one monotone function maps both to the uniform law. -/

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.JumpRisk.OnLine

variable {f v : ℝ → ℝ} {M V : ℝ}

/-- The mass to the left of x. -/
def below (f : ℝ → ℝ) (x : ℝ) : ℝ := ∫ t in Iic x, f t

/-- A law is determined by a monotone function that maps it to the uniform law. -/
theorem law_unique {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {Φ : ℝ → ℝ} (hΦ : Monotone Φ) (hμ : μ.map Φ = uniformTime) (hν : ν.map Φ = uniformTime) :
    μ = ν := by
  have key (κ : Measure ℝ) (hκ : κ.map Φ = uniformTime) (t : ℝ) :
      κ (Iic t) = uniformTime (Iic (Φ t)) := by
    rw [← hκ, Measure.map_apply hΦ.measurable measurableSet_Iic]
    refine le_antisymm (measure_mono fun x hx => hΦ hx) ?_
    have h1 : κ (Φ ⁻¹' {Φ t}) = 0 := by
      rw [← Measure.map_apply hΦ.measurable (measurableSet_singleton _), hκ]
      exact measure_mono_null (fun x hx => hx)
        (Measure.absolutelyContinuous_of_le Measure.restrict_le_self (by simp))
    refine (measure_mono (t := Iic t ∪ Φ ⁻¹' {Φ t}) fun x hx => ?_).trans
      ((measure_union_le _ _).trans_eq (by rw [h1, add_zero]))
    rcases le_total x t with h | h
    · exact Or.inl h
    · exact Or.inr (le_antisymm hx (hΦ h))
  exact Measure.ext_of_Iic _ _ fun t => (key μ hμ t).trans (key ν hν t).symm

namespace LineV
variable (h : LineV f M v V)
include h

theorem iint (a b : ℝ) : IntervalIntegrable f volume a b := h.int.intervalIntegrable

theorem below_sub (x y : ℝ) : below f y - below f x = ∫ t in x..y, f t :=
  intervalIntegral.integral_Iic_sub_Iic h.int.integrableOn h.int.integrableOn

theorem below_mono : Monotone (below f) := fun x y hxy => sub_nonneg.mp (by
  rw [h.below_sub]; exact intervalIntegral.integral_nonneg_of_forall hxy h.nonneg)

theorem below_mem (x : ℝ) : below f x ∈ Icc (0:ℝ) 1 :=
  ⟨integral_nonneg h.nonneg,
    (setIntegral_le_integral h.int (ae_of_all _ h.nonneg)).trans_eq h.total⟩

theorem below_cont : Continuous (below f) := by
  have h1 : below f = fun x => below f 0 + ∫ t in (0:ℝ)..x, f t :=
    funext fun x => by rw [← h.below_sub]; ring
  rw [h1]
  exact continuous_const.add (intervalIntegral.continuous_primitive (fun a b => h.iint a b) 0)

theorem below_bot : Tendsto (below f) atBot (𝓝 0) := by
  have h1 := (intervalIntegral_tendsto_integral_Iic (a := id) 0 h.int.integrableOn
    tendsto_id).const_sub (below f 0)
  change Tendsto _ _ (𝓝 (below f 0 - below f 0)) at h1
  rw [sub_self] at h1
  refine h1.congr fun x => ?_
  rw [id, ← h.below_sub]; ring

theorem below_top : Tendsto (below f) atTop (𝓝 1) := by
  have h1 := (intervalIntegral_tendsto_integral_Ioi (b := id) 0 h.int.integrableOn
    tendsto_id).const_add (below f 0)
  rw [below, intervalIntegral.integral_Iic_add_Ioi h.int.integrableOn h.int.integrableOn,
    h.total] at h1
  refine h1.congr fun x => ?_
  change below f 0 + _ = _
  rw [id, ← h.below_sub]; ring

theorem law_Iic (x : ℝ) : tailLaw f (Iic x) = ENNReal.ofReal (below f x) := by
  rw [tailLaw, withDensity_apply _ measurableSet_Iic,
    ← ofReal_integral_eq_lintegral_ofReal h.int.integrableOn (ae_of_all _ h.nonneg)]
  rfl

/-- **The distribution function of an observation is uniform.** -/
theorem below_law : (tailLaw f).map (below f) = uniformTime := by
  have := h.density.prob
  have hm := h.below_cont.measurable
  refine Measure.ext_of_Iic _ _ fun t => ?_
  rw [Measure.map_apply hm measurableSet_Iic, uniformTime, Measure.restrict_apply measurableSet_Iic]
  have e2 : Iic t ∩ Ioc 0 1 = Ioc 0 (min t 1) := by
    ext x; simp only [mem_inter_iff, mem_Iic, mem_Ioc, le_min_iff]; tauto
  rw [e2, Real.volume_Ioc, sub_zero]
  have hsurj {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) : ∃ d, below f d = s :=
    mem_range_of_exists_le_of_exists_ge h.below_cont
      ((h.below_bot.eventually_le_const hs.1).exists)
      ((h.below_top.eventually_const_le hs.2).exists)
  rcases le_or_gt 1 t with ht | ht
  · have : below f ⁻¹' Iic t = univ :=
      eq_univ_of_forall fun x => (h.below_mem x).2.trans ht
    rw [this, measure_univ, min_eq_right ht, ENNReal.ofReal_one]
  rw [min_eq_left ht.le]
  apply le_antisymm
  · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    rcases lt_or_ge t 0 with h0 | h0
    · have : below f ⁻¹' Iic t = ∅ := eq_empty_of_forall_notMem fun x hx =>
        ((h.below_mem x).1.trans hx).not_gt h0
      rw [this, measure_empty]; exact zero_le
    · have hs : min (t+ε) ((t+1)/2) ∈ Ioo (0:ℝ) 1 :=
        ⟨lt_min (by positivity) (by linarith), (min_le_right _ _).trans_lt (by linarith)⟩
      have hts : t < min (t+ε) ((t+1)/2) :=
        lt_min (by linarith [NNReal.coe_pos.mpr hε]) (by linarith)
      obtain ⟨d, hd⟩ := hsurj hs
      refine (measure_mono (t := Iic d) fun x hx => ?_).trans ?_
      · by_contra hxd
        exact (hts.trans_eq hd.symm).not_ge ((h.below_mono (not_le.mp hxd).le).trans hx)
      · rw [h.law_Iic, hd]
        refine (ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans ?_
        rw [ENNReal.ofReal_add h0 ε.coe_nonneg, ENNReal.ofReal_coe_nnreal]
  · rcases le_or_gt t 0 with h0 | h0
    · rw [ENNReal.ofReal_of_nonpos h0]; exact zero_le
    · obtain ⟨d, hd⟩ := hsurj ⟨h0, ht⟩
      rw [← hd, ← h.law_Iic]
      exact measure_mono fun x hx => h.below_mono hx

/-- Levels of the distribution function are null sets. -/
theorem ae_ne (s : ℝ) : ∀ᵐ x ∂tailLaw f, below f x ≠ s := by
  have h2 : ∀ᵐ u ∂uniformTime, u ≠ s := ae_restrict_of_ae (Measure.ae_ne volume _)
  rw [← h.below_law] at h2
  exact ae_of_ae_map h.below_cont.measurable.aemeasurable h2

end LineV
end OracleCount.JumpRisk.OnLine
