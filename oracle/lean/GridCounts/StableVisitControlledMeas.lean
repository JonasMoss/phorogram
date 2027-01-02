module
public import GridCounts.StableVisitRealizedWindow
import Mathlib.Tactic

/-! # Measurable control of the candidate sites

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Intersect each finite certificate with the lattice. The resulting
certificates range over a countable family even for an unbounded lattice.
-/

open Real MeasureTheory Finset
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

theorem measurableSet_visitCandidate (b : ℝ) (P r : ℕ) (D : ℝ)
    (x : ℕ → ℝ) (j i : ℕ) (z : ℝ) :
    MeasurableSet {p | visitCandidate b P r (linePath p) D x j i z} := by
  simp only [visitCandidate,Set.ofPred_exists]
  refine MeasurableSet.iUnion fun a => MeasurableSet.iUnion fun c => ?_
  by_cases ha : visitSpan b P r i x j a c
  case neg => simp [ha]
  by_cases hz : z ∈ Set.Icc (x a) (x c)
  case neg => simp only [visitTube,Set.mem_ofPred_eq,hz,false_and,and_false]; simp
  simp only [ha,true_and,visitTube,Set.mem_ofPred_eq,hz]
  exact measurableSet_le (by unfold splitChord linePath; fun_prop) measurable_const

theorem measurableSet_visitControlled (u b : ℝ) (P r : ℕ) (D J H : ℝ)
    (x : ℕ → ℝ) (j : ℕ) (y : ℕ → ℝ) (m i : ℕ) :
    MeasurableSet {p | visitControlled u b P r (linePath p) D J H x j y m i} := by
  let S := latticeSites 0 u
  have hS : S.Countable := Set.countable_range _
  let T := {U : Finset ℝ | (↑U : Set ℝ) ⊆ S ∧ (U.card:ℝ) ≤ J}
  have hT : T.Countable := by
    refine ((Set.countable_ofPred_finite_subset hS).preimage
      (f:=fun U : Finset ℝ => (↑U : Set ℝ)) Finset.coe_injective).mono ?_
    intro U hU
    exact ⟨U.finite_toSet,hU.1⟩
  let E (U : Finset ℝ) := {p | (∀ z ∈ U, visitSmooth u (H*√u) (linePath p) z) ∧
    ∀ z ∈ S, visitCandidate b P r (linePath p) D x j i z ∨
      visitCandidate b P r (linePath p) D y m i z → z ∈ U}
  have he : {p | visitControlled u b P r (linePath p) D J H x j y m i} =
      ⋃ U ∈ T, E U := by
    ext p
    rw [Set.mem_iUnion₂]
    constructor
    · rintro ⟨U,hj,hs,hc⟩
      refine ⟨U.filter (· ∈ S),⟨fun z hz => (mem_filter.mp hz).2,
        (Nat.cast_le.mpr (card_filter_le _ _)).trans hj⟩,?_,?_⟩
      · exact fun z hz => hs _ (mem_filter.mp hz).1
      exact fun z hz h => mem_filter.mpr ⟨hc z hz h,hz⟩
    rintro ⟨U,hu,hs,hc⟩
    exact ⟨U,hu.2,hs,hc⟩
  rw [he]
  refine MeasurableSet.biUnion hT fun U _ => ?_
  simp only [E,Set.ofPred_and,Set.ofPred_forall]
  apply MeasurableSet.inter
  · refine U.measurableSet_biInter fun z _ => ?_
    simp only [visitSmooth,Set.ofPred_and]
    exact (measurableSet_le (by unfold linePath; fun_prop) measurable_const).inter
      (measurableSet_le (by unfold linePath; fun_prop) measurable_const)
  refine MeasurableSet.biInter hS fun z _ => ?_
  by_cases hz : z ∈ U
  · simp [hz]
  simp only [hz,imp_false]
  exact ((measurableSet_visitCandidate b P r D x j i z).union
    (measurableSet_visitCandidate b P r D y m i z)).compl

end OracleCount.GridCone
