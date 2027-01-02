module
public import GridCounts.StableVisitColorRestrict
import Mathlib.Tactic

/-! # Marks outside the active sites need no color condition

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Keep all bits outside the active sites. They can record marks but
do not change the sample, so only active marks need the exchange color.
-/

open Finset
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

theorem VisitScheme.partners.of_active {k : ℕ} {D b : ℝ} {S : VisitScheme k}
    {U : Set (Fin k)} {z w : Fin k → ℝ} {P R : Finset (Fin k)}
    (h : (S.restrict U).partners D b z w P R)
    (hp : ∀ i ∈ P, i ∈ S.sites → i ∈ U) (hr : ∀ i ∈ R, i ∈ S.sites → i ∈ U) :
    S.partners D b z w P R := by
  obtain ⟨f,rfl,hc⟩ := h
  let g (i : Fin k) := if i ∈ S.sites ∧ i ∉ U then false else f i
  refine ⟨g,?_,?_⟩
  · apply (visitHeights_bijective k).1
    funext i
    rw [flipAt_height,flipAt_height,S.restrict_heights,swap,visitLift_heights]
    by_cases hi : i ∈ U
    · simp [g,hi,visitExchange]
    by_cases hs : i ∈ S.sites <;> simp [g,hi,hs,visitExchange]
  have he : visitMiss P R g = visitMiss P R f := by
    refine filter_congr fun i hi => ?_
    have hu := (mem_union.mp hi).elim (hp i) (hr i)
    have hn : ¬ (i ∈ S.sites ∧ i ∉ U) := fun h => h.2 (hu h.1)
    simp only [g,ite_eq_right hn]
  rwa [he]

end OracleCount.GridCone
