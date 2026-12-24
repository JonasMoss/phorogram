module

public import Information.Joint
public import Mathlib.Tactic

@[expose] public section

/-! # An entropy budget for a finite measurable selector
The graph law has likelihood ratio 1/pᵢ on decision i and vanishes off the graph. -/
open MeasureTheory InformationTheory Real
open scoped ENNReal
noncomputable section
namespace OracleCount.Information

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [Fintype Y] [MeasurableSingletonClass Y]

private theorem finite_entropy_le (ν : Measure Y) [IsProbabilityMeasure ν] :
    (∫ y, -log (ν.real {y}) ∂ν) ≤ log (Fintype.card Y) := by
  have hsum : ∑ y : Y, ν.real {y} = 1 := by
    simp
  have : Nonempty Y := by
    by_contra! h
    simp at hsum
  let N : ℝ := Fintype.card Y
  have hn : 0 < N := by unfold N; positivity
  rw [integral_fintype (Integrable.of_finite)]
  calc
    _ ≤ ∑ y : Y, (ν.real {y} * log N + (1 / N - ν.real {y})) := by
      refine Finset.sum_le_sum fun y _ => ?_
      rw [smul_eq_mul]
      rcases (measureReal_nonneg (μ := ν) (s := {y})).eq_or_lt with h|h
      · rw [← h]; simp; positivity
      have hh := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos
        (by positivity : 0 < (1/N) / ν.real {y})) h.le
      rw [log_div (by positivity) h.ne', log_div one_ne_zero hn.ne', log_one, mul_sub _ (_ / _),
        mul_div_cancel₀ _ h.ne'] at hh
      linarith
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib,
        hsum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      change 1 * log N + (N * (1/N) - 1) = log N
      field_simp
      ring

private theorem graph_density {μ : Measure X} [IsProbabilityMeasure μ] {y : X → Y}
    (hy : Measurable y) :
    μ.map (fun x => (x,y x)) =
      (μ.prod (μ.map y)).withDensity
        ({z : X × Y | z.2 = y z.1}.indicator (fun z => ((μ.map y) {z.2})⁻¹)) := by
  let ν := μ.map y
  have : IsProbabilityMeasure ν := inferInstanceAs (IsProbabilityMeasure (μ.map y))
  let d := {z : X × Y | z.2 = y z.1}.indicator (fun z => (ν {z.2})⁻¹)
  have hd : Measurable d :=
    ((measurable_of_finite (fun u => (ν {u})⁻¹)).comp measurable_snd).indicator
      (measurableSet_eq_fun measurable_snd (hy.comp measurable_fst))
  have ha : ∀ᵐ x ∂μ, ν {y x} ≠ 0 := by
    have hall : ∀ᵐ x ∂μ, ∀ u : Y, y x = u → ν {u} ≠ 0 := by
      apply ae_all_iff.mpr
      intro u
      by_cases hu : ν {u} = 0
      · have hm : μ (y ⁻¹' {u}) = 0 := (Measure.map_apply hy (measurableSet_singleton u)).symm.trans hu
        rw [ae_iff]
        simpa [hu, Set.preimage] using hm
      exact ae_of_all _ fun _ _ => hu
    exact hall.mono fun x hx => hx _ rfl
  have hG : Measurable (fun x => (x,y x)) := measurable_id.prodMk hy
  ext s hs
  change μ.map (fun x => (x,y x)) s = (μ.prod ν).withDensity d s
  rw [Measure.map_apply hG hs, withDensity_apply _ hs,
    ← lintegral_indicator hs, lintegral_prod _ (hd.indicator hs).aemeasurable,
    ← one_mul (μ _), ← lintegral_indicator_const (hG hs)]
  refine lintegral_congr_ae ?_
  filter_upwards [ha] with x hx
  have he : (fun u => s.indicator d (x,u)) =
      ({y x} : Set Y).indicator (fun u => s.indicator (fun z => (ν {z.2})⁻¹) (x,u)) := by
    funext u
    by_cases hu : u = y x <;> by_cases hs' : (x,u) ∈ s <;> simp only
      [d, Set.indicator, Set.mem_ofPred_eq, Set.mem_singleton_iff, hu, hs', ite_true, ite_false]
  rw [he, lintegral_indicator (measurableSet_singleton _), lintegral_singleton]
  by_cases h : (x,y x) ∈ s
  · simp [h, ENNReal.inv_mul_cancel hx (measure_ne_top _ _)]
  · simp [h]

/-- The mutual information of any finite measurable deterministic decision
is the Shannon entropy of its output distribution. -/
theorem graph_info_eq_entropy {μ : Measure X} [IsProbabilityMeasure μ] {y : X → Y}
    (hy : Measurable y) :
    mutualInfo (μ.map (fun x => (x,y x))) =
      ENNReal.ofReal (∫ u, -log ((μ.map y).real {u}) ∂μ.map y) := by
  let G := fun x => (x,y x)
  have hG : Measurable G := measurable_id.prodMk hy
  let ν := μ.map y
  let ρ := μ.map G
  let Q := μ.prod ν
  have hfst : ρ.fst = μ := (Measure.fst_map_prodMk (μ := μ) measurable_id hy).trans Measure.map_id
  have hsnd : ρ.snd = ν := Measure.snd_map_prodMk (μ := μ) measurable_id hy
  let d := {z : X × Y | z.2 = y z.1}.indicator (fun z => (ν {z.2})⁻¹)
  have hd : Measurable d :=
    ((measurable_of_finite (fun u => (ν {u})⁻¹)).comp measurable_snd).indicator
      (measurableSet_eq_fun measurable_snd (hy.comp measurable_fst))
  have he : ρ = Q.withDensity d := graph_density hy
  have hac : ρ ≪ Q := he ▸ withDensity_absolutelyContinuous Q d
  have hr : ρ.rnDeriv Q =ᵐ[ρ] d := by
    apply hac.ae_le
    rw [he]
    exact Measure.rnDeriv_withDensity Q hd
  let L := fun u => -log (ν.real {u})
  have hL : Integrable L ν := Integrable.of_finite
  have hmeas : Measurable L := measurable_of_finite _
  have hgraph : ∀ᵐ z ∂ρ, z.2 = y z.1 :=
    (ae_map_iff hG.aemeasurable
      (measurableSet_eq_fun measurable_snd (hy.comp measurable_fst))).mpr (ae_of_all _ fun _ => rfl)
  have hllr : llr ρ Q =ᵐ[ρ] (L ∘ Prod.snd) := by
    filter_upwards [hr, hgraph] with z hz hzy
    simp [llr, hz, d, hzy, L, measureReal_def]
  have hi : Integrable (llr ρ Q) ρ := by
    rw [integrable_congr hllr, ← integrable_map_measure hmeas.aestronglyMeasurable
      measurable_snd.aemeasurable]
    change Integrable L ρ.snd
    rwa [hsnd]
  change mutualInfo ρ = ENNReal.ofReal (∫ u, L u ∂ν)
  rw [mutualInfo,hfst,hsnd]
  change klDiv ρ Q = _
  rw [klDiv_of_ac_of_integrable hac hi, probReal_univ, probReal_univ, add_sub_cancel_right,
    integral_congr_ae hllr]
  congr 1
  rw [← hsnd, Measure.snd, integral_map measurable_snd.aemeasurable hmeas.aestronglyMeasurable]
  rfl

theorem graph_info_le_log_card {μ : Measure X} [IsProbabilityMeasure μ] {y : X → Y}
    (hy : Measurable y) :
    mutualInfo (μ.map (fun x => (x,y x))) ≤ ENNReal.ofReal (log (Fintype.card Y)) := by
  rw [graph_info_eq_entropy hy]
  exact ENNReal.ofReal_le_ofReal (finite_entropy_le _)

end OracleCount.Information
