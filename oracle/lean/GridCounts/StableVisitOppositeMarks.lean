module
public import GridCounts.StableVisitOppositeBound
import Mathlib.Tactic

/-! # Marking possible sites in the other strip

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Mark all translated contacts on a bin if their number is below
the cap. This does not require knowing the partner sample.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {u t A B K D M ε ρ : ℝ} {k l r j n : ℕ} {W V : ℝ → ℝ}
    {x y : ℕ → ℝ} {P : Finset ℕ} {a : VisitFlag k l r} {T : Set ℝ}
variable [NeZero k] {b H J κ δ : ℝ} {p w : Path × Path} {m : Fin k} {i : ℕ}


def visitOppositeMarks (hu : 0 < u) (D H : ℝ) (n : ℕ) (a : VisitFlag k l r)
    (x : ℕ → ℝ) (j : ℕ) (W : ℝ → ℝ) : Finset (Fin k) :=
  (range (j-1)).biUnion fun i =>
    let U := visitExteriorPoints hu (x (i+1)) (x (i+2)) H (visitOpposite u D x a i) W
    univ.filter fun m => U.card < n ∧ visitTime u m ∈ U

theorem visitOppositeMarks.card (hu : 0 < u) :
    (visitOppositeMarks hu D H n a x j W).card ≤ j*n := by
  refine card_biUnion_le.trans ?_
  refine le_trans (b:=∑ _i ∈ range (j-1), n) (sum_le_sum ?_) ?_
  · intro i _
    let U := visitExteriorPoints hu (x (i+1)) (x (i+2)) H (visitOpposite u D x a i) W
    let V := univ.filter fun m : Fin k => U.card < n ∧ visitTime u m ∈ U
    change V.card ≤ n
    by_cases h : U.card < n
    · have hs : V.image (visitTime u) ⊆ U := by
        intro z hz
        obtain ⟨m,hm,rfl⟩ := mem_image.mp hz
        exact (mem_filter.mp hm).2.2
      simpa only [card_image_of_injective _ (visitTime_injective hu)] using
        (card_le_card hs).trans h.le
    simp [V,h]
  simp only [sum_const,card_range,smul_eq_mul]
  exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)

theorem visitOppositeMarks.mem (hu : 0 < u) (hi : i ∈ range (j-1))
    (hw : x (i+2)-x (i+1) ≤ b)
    (hg : ∀ m ∈ visitGuard u a, visitTime u m ≤ x (i+1) ∨ x (i+2) ≤ visitTime u m)
    (hf : i ∉ visitOppositeFaults hu D b H n a x j W)
    (hz : visitTime u m ∈ latticeSites 0 u ∩ Icc (x (i+1)+u) (x (i+2)-u))
    (hh : |W (visitTime u m) - visitOpposite u D x a i W (visitTime u m)| ≤ H) :
    m ∈ visitOppositeMarks hu D H n a x j W := by
  refine mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨mem_univ _,?_,mem_filter.mpr ⟨?_,hh⟩⟩⟩
  · exact lt_of_not_ge fun h => hf (mem_filter.mpr ⟨hi,hw,hg,h⟩)
  exact (sampleSites_finite _ _ _ hu).mem_toFinset.mpr hz

theorem measurableSet_visitOppositeMarks (hu : 0 < u) (D H : ℝ) (n : ℕ) (a : VisitFlag k l r)
    (x : ℕ → ℝ) (j : ℕ) (m : Fin k) :
    MeasurableSet {W | m ∈ visitOppositeMarks hu D H n a x j W} := by
  simp only [visitOppositeMarks,mem_biUnion,mem_filter,mem_univ,true_and,Set.ofPred_exists,
    Set.ofPred_and]
  refine MeasurableSet.iUnion fun i => (MeasurableSet.const _).inter ?_
  have hf : Measurable (visitOpposite u D x a i) := by
    refine Measurable.of_eval fun z => ?_
    unfold visitOpposite VisitLayout.displacement splitChord
    dsimp only
    split <;> fun_prop
  have hc := (measurableSet_visitExteriorPoints hu (x (i+1)) (x (i+2)) H _ hf n).compl
  simp only [Set.compl_ofPred,not_le] at hc
  refine hc.inter ?_
  simp only [visitExteriorPoints,mem_filter,Set.ofPred_and]
  exact (MeasurableSet.const _).inter (measurableSet_le (by fun_prop) measurable_const)

end OracleCount.GridCone
