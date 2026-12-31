module
public import GridCounts.PathDense
import Mathlib.Tactic

/-! # Lifting a joint law through the grid evaluation map

For oracle/notes/ratio-one-general.md, §4. If the grid marginal is
the image of a continuous path law, recover that law and preserve the
full joint distribution on evaluation.
-/

open MeasureTheory ProbabilityTheory Set Filter Real
open scoped NNReal ENNReal Topology Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open GeneralPilot

theorem path_recover {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [Nonempty β] {F : β → γ} (hf : MeasurableEmbedding F)
    {J : Measure (α × γ)} [IsProbabilityMeasure J] {G : Measure β} (hj : J.snd = G.map F) :
    ∃ L : Measure (α × β), IsProbabilityMeasure L ∧ L.fst = J.fst ∧ L.snd = G ∧
      L.map (Prod.map id F) = J := by
  obtain ⟨g,hg,hgf⟩ := path_lift hf
  have h : Measurable (Prod.map (id : α → α) g) := measurable_id.prodMap hg
  refine ⟨_,(Measure.isProbabilityMeasure_map_iff (μ := J) h.aemeasurable).mpr inferInstance,?_,?_,?_⟩
  · rw [Measure.fst,Measure.map_map measurable_fst h]
    rfl
  · rw [Measure.snd,Measure.map_map measurable_snd h]
    change J.map (g ∘ Prod.snd) = G
    rw [← Measure.map_map hg measurable_snd,← Measure.snd,hj,Measure.map_map hg hf.measurable,
      hgf.id,Measure.map_id]
  · have ha : ∀ᵐ z ∂J, z.2 ∈ range F := by
      apply (ae_map_iff (μ := J) measurable_snd.aemeasurable hf.measurableSet_range).mp
      rw [← Measure.snd,hj]
      apply (ae_map_iff hf.measurable.aemeasurable hf.measurableSet_range).mpr
      exact Eventually.of_forall fun t => mem_range_self t
    rw [Measure.map_map (measurable_id.prodMap hf.measurable) h]
    conv_rhs => rw [← Measure.map_id (μ := J)]
    apply Measure.map_congr
    filter_upwards [ha] with z hz
    obtain ⟨t,ht⟩ := hz
    exact Prod.ext rfl (show F (g z.2) = z.2 by rw [← ht,hgf t])

end OracleCount.GridCone
