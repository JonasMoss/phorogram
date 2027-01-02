module
public import GridCounts.StableVisitRealizedWindow
import Mathlib.Tactic

/-! # Measurable increment records of marked path events

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Approximate a path event from inside by compact sets and take their
images under the continuous increment map. Every record in the union
has a genuine path witness, and almost every path in the event is covered.
-/

open Real Set MeasureTheory ProbabilityTheory Filter OracleCount.Penalised.Local
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {k : ℕ} {u ε : ℝ}

theorem visit_lift_law (_hu : 0 < u) (he : 0 < ε)
    (E : Set (Path × Path)) (hE : MeasurableSet E) :
    ∃ F : Set (Fin k → ℝ), MeasurableSet F ∧ F ⊆ lineSteps k 0 u '' E ∧
      lineLaw.real (E \ (lineSteps k 0 u ⁻¹' F)) ≤ ε := by
  obtain ⟨K,hKE,hK,hm⟩ := hE.exists_isCompact_sdiff_lt (measure_ne_top lineLaw E)
    (ENNReal.ofReal_pos.mpr he).ne'
  have hc : Continuous (lineSteps k 0 u) := by unfold lineSteps linePath; fun_prop
  refine ⟨_,(hK.image hc).measurableSet,image_mono hKE,?_⟩
  refine (measureReal_mono (sdiff_subset_sdiff_right (subset_preimage_image _ _))).trans ?_
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hm.le).trans_eq (ENNReal.toReal_ofReal he.le)

theorem visit_lift_law_ae (hu : 0 < u) (E : Set (Path × Path)) (hE : MeasurableSet E) :
    ∃ F : Set (Fin k → ℝ), MeasurableSet F ∧ F ⊆ lineSteps k 0 u '' E ∧
      ∀ᵐ p ∂lineLaw, p ∈ E → lineSteps k 0 u p ∈ F := by
  choose F hm hf he using fun n : ℕ =>
    visit_lift_law (k:=k) hu (show 0 < 1 / ((n:ℝ)+1) by positivity) E hE
  refine ⟨⋃ n, F n,MeasurableSet.iUnion hm,iUnion_subset hf,?_⟩
  rw [ae_iff,← measureReal_eq_zero_iff]
  refine le_antisymm (ge_of_tendsto' tendsto_one_div_add_atTop_nhds_zero_nat ?_) measureReal_nonneg
  intro n
  refine (measureReal_mono ?_).trans (he n)
  intro p hp
  exact ⟨by_contra fun h => hp (fun h' => (h h').elim),
    fun h => hp (fun _ => mem_iUnion.mpr ⟨n,h⟩)⟩

end OracleCount.GridCone
