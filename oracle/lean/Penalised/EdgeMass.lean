module
public import Penalised.GlueExpected
import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic

/-! The empirical mass of a deterministic interval is unbiased. -/
open MeasureTheory Set Filter
noncomputable section
@[expose] public section
namespace OracleCount.Penalised

variable {f : ℝ → ℝ}

private theorem mass_interval (hf : H1Density f) {l r : ℝ}
    (hl : 0 ≤ l) (hr : r ≤ 1) (hlr : l ≤ r) :
    prim (ext f) r - prim (ext f) l = ∫ t in l..r, f t := by
  rw [prim_sub hf.dens.cont]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le hlr] at ht
  exact ext_eq (Icc_subset_Icc hl hr ht)

private theorem law_interval (hf : H1Density f) {l r : ℝ}
    (hl : 0 ≤ l) (hr : r ≤ 1) (hlr : l ≤ r) :
    (densLaw f).real (Ico l r) = ∫ t in l..r, f t := by
  rw [← hf.law_ext, measureReal_def, densLaw, withDensity_apply _ measurableSet_Ico,
    Measure.restrict_restrict measurableSet_Ico]
  have he : (Ico l r ∩ Ioc 0 1 : Set ℝ) =ᵐ[volume] Ioc l r := by
    filter_upwards [Measure.ae_ne volume l, Measure.ae_ne volume r] with x hx hx'
    refine ⟨fun h => ⟨h.1.1.lt_of_ne hx.symm, h.1.2.le⟩, fun h => ?_⟩
    exact ⟨⟨h.1.le, h.2.lt_of_ne hx'⟩, hl.trans_lt h.1, h.2.trans hr⟩
  rw [Measure.restrict_congr_set he, ← integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall hf.dens.nonneg) hf.dens.cont.aestronglyMeasurable,
    ← intervalIntegral.integral_of_le hlr, ← prim_sub hf.dens.cont,
    mass_interval hf hl hr hlr]

theorem edge_mass {a b : ℝ} {f : ℝ → ℝ} {n : ℕ}
    (hf : H1Density f) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) (hn : 0 < n) :
    Integrable (fun X => sampleMass X a b) (iidLaw (densLaw f) n) ∧
      (∫ X, sampleMass X a b ∂iidLaw (densLaw f) n) = ∫ t in a..b, f t := by
  have := hf.prob
  let g := (Ico a b).indicator (fun _ => (1:ℝ))
  let μ := iidLaw (densLaw f) n
  have hg : MemLp g 2 (densLaw f) := (memLp_const _).indicator measurableSet_Ico.nullMeasurableSet
  have hm (i : Fin n) : MeasurePreserving (fun X : Fin n → ℝ => X i) μ (densLaw f) :=
    measurePreserving_eval (fun _ => densLaw f) i
  have hi (i : Fin n) : Integrable (fun X => g (X i)) μ := (hg.comp_measurePreserving (hm i)).integrable (by norm_num)
  have he (i : Fin n) : (∫ X, g (X i) ∂μ) = (densLaw f).real (Ico a b) := by
    rw [← integral_map (hm i).measurable.aemeasurable (show AEStronglyMeasurable g (μ.map (fun X => X i)) by rw [(hm i).map_eq]; exact hg.aestronglyMeasurable), (hm i).map_eq]
    simp [g,integral_indicator_const,measurableSet_Ico]
  have ht : (fun X : Fin n → ℝ => sampleMass X a b) = fun X => (∑ i, g (X i)) / n := by
    ext X
    simp [sampleMass,g,indicator,mem_Ico]
  rw [ht]
  refine ⟨(integrable_finsetSum _ (fun i _ => hi i)).div_const _,?_⟩
  change (∫ X, (∑ i, g (X i)) / n ∂μ) = _
  rw [integral_div, integral_finsetSum _ (fun i _ => hi i)]
  simp only [he, Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [mul_div_cancel_left₀ _ (by positivity : (n:ℝ) ≠ 0), law_interval hf ha hb hab]

end OracleCount.Penalised
