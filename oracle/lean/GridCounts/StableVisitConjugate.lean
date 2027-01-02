module
public import GridCounts.StableVisitHeights
import Mathlib.Tactic

/-! # Transporting a height transformation to grid increments

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
The grid starts at zero. Apply the prescribed map to every remaining
height and take first differences to recover the changed increments.
-/

open MeasureTheory
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {k : ℕ}

def visitDelta (F : (Fin k → ℝ) → (Fin k → ℝ)) (v : Fin k → ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => if h : n < k then F (visitHeights v) ⟨n,h⟩ - visitHeights v ⟨n,h⟩ else 0

def visitLift (F : (Fin k → ℝ) → (Fin k → ℝ)) (v : Fin k → ℝ) :=
  visitMove v (visitDelta F v)

theorem visitLift_heights (F : (Fin k → ℝ) → (Fin k → ℝ)) (v : Fin k → ℝ) :
    visitHeights (visitLift F v) = F (visitHeights v) := by
  funext i
  rw [visitLift,visitHeights_move v (visitDelta F v) rfl,visitDelta,dite_eq_left i.isLt]
  exact add_sub_cancel ..

theorem visitLift_preserving {F : (Fin k → ℝ) → (Fin k → ℝ)}
    (h : MeasurePreserving F volume volume) : MeasurePreserving (visitLift F) volume volume := by
  have hp := visitHeights_preserving k
  have he := hp.measurable.measurableEmbedding (visitHeights_bijective k).1
  have hcomp : MeasurePreserving (visitHeights ∘ visitLift F) volume volume := by
    rw [show visitHeights ∘ visitLift F = F ∘ visitHeights from funext (visitLift_heights F)]
    exact h.comp hp
  have hm := he.measurable_comp_iff.mp hcomp.measurable
  refine ⟨hm,he.map_injective ?_⟩
  rw [Measure.map_map hp.measurable hm,hcomp.map_eq,hp.map_eq]

theorem visitLift_involutive {F : (Fin k → ℝ) → (Fin k → ℝ)}
    (h : Function.Involutive F) : Function.Involutive (visitLift F) := by
  intro v
  apply (visitHeights_bijective k).1
  rw [visitLift_heights,visitLift_heights,h]

end OracleCount.GridCone
