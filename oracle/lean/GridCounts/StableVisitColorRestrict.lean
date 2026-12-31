module
public import GridCounts.StableVisitPartnerRate
import Mathlib.Tactic

/-! # Recovering partners after restricting the exchange sites

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Turn off all bits outside the exchange color. When that color contains
the marks of both samples, this preserves the entire set of misses.
-/

open Finset
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

theorem VisitScheme.partners.of_restrict {k : ℕ} {D b : ℝ} {S : VisitScheme k}
    {U : Set (Fin k)} {z w : Fin k → ℝ} {P R : Finset (Fin k)}
    (h : (S.restrict U).partners D b z w P R) (hp : ∀ i ∈ P, i ∈ U) (hr : ∀ i ∈ R, i ∈ U) :
    S.partners D b z w P R := by
  obtain ⟨f,rfl,hc⟩ := h
  let g (i : Fin k) := if i ∈ U then f i else false
  refine ⟨g,?_,?_⟩
  · apply (visitHeights_bijective k).1
    funext i
    rw [flipAt_height,flipAt_height,S.restrict_heights,swap,visitLift_heights]
    by_cases hi : i ∈ U <;> simp [g,hi,visitExchange]
  have he : visitMiss P R g = visitMiss P R f := by
    refine filter_congr fun i hi => ?_
    have hu := (mem_union.mp hi).elim (hp i) (hr i)
    simp [g,hu]
  rwa [he]

end OracleCount.GridCone
