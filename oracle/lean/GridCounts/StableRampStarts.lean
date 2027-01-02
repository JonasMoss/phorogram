module
public import GridCounts.StableCellRun
import Mathlib.Tactic

/-! # Starts near marked intervals

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
A start followed by P bins of which at least one is long leaves a
closed interval of length d within P+1 steps. Thus the starts in this
interval outside the short runs have index span at most P.
-/

open Real MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


open Finset

def rampStarts (I : Finset ℕ) (d : ℝ) (y : ℕ → ℝ) (m : ℕ) :=
  (range m).filter fun i : ℕ => ∃ a ∈ I, (a:ℝ)*d-d ≤ y i ∧ y i ≤ ((a:ℝ)+2)*d

variable {S : Set ℝ} {r : ℝ} {y : ℕ → ℝ} {m : ℕ}

private theorem Route.rampStarts_one (hy : Route S 0 r y m) (d a : ℝ) (P : ℕ) :
    (((range m) \ shortRuns d P y m).filter
      fun i => a ≤ y i ∧ y i ≤ a+d).card ≤ P+1 := by
  let A := ((range m) \ shortRuns d P y m).filter fun i => a ≤ y i ∧ y i ≤ a+d
  change A.card ≤ P+1
  by_cases hA : A.Nonempty
  · let i := A.min' hA
    obtain ⟨hi,hl,_⟩ := mem_filter.mp (show i ∈ A from min'_mem _ hA)
    obtain ⟨hi,hn⟩ := mem_sdiff.mp hi
    have hi' := mem_range.mp hi
    have hsub : A ⊆ Icc i (i+P) := by
      intro k hk
      refine mem_Icc.mpr ⟨min'_le _ _ hk,le_of_not_gt fun h => ?_⟩
      obtain ⟨hk,_,hu⟩ := mem_filter.mp hk
      have hk' := mem_range.mp (mem_sdiff.mp hk).1
      apply hn
      refine mem_filter.mpr ⟨hi,by omega,?_⟩
      intro v hv hv'
      have h₁ := hy.mono.monotoneOn hi'.le (show v ≤ m by omega) (show i ≤ v by omega)
      have h₂ := hy.mono.monotoneOn (show v+1 ≤ m by omega) hk'.le (show v+1 ≤ k by omega)
      linarith only [hl,hu,h₁,h₂]
    exact (card_le_card hsub).trans (by rw [Nat.card_Icc]; omega)
  rw [not_nonempty_iff_eq_empty.mp hA,card_empty]
  omega

theorem Route.rampStarts_three_le (hy : Route S 0 r y m) (I : Finset ℕ) (d : ℝ) (P : ℕ) :
    (rampStarts I d y m).card ≤ (shortRuns d P y m).card + 3*(P+1)*I.card := by
  let A (z : ℝ) := ((range m) \ shortRuns d P y m).filter fun i => z ≤ y i ∧ y i ≤ z+d
  let U (a : ℕ) := A (a*d-d) ∪ A (a*d) ∪ A (a*d+d)
  have hu (a : ℕ) : (U a).card ≤ 3*(P+1) := by
    have ha (z : ℝ) : (A z).card ≤ P+1 := hy.rampStarts_one d z P
    refine (card_union_le _ _).trans ((Nat.add_le_add (card_union_le _ _) (ha _)).trans ?_)
    exact (Nat.add_le_add (Nat.add_le_add (ha _) (ha _)) le_rfl).trans (by omega)
  have hs : rampStarts I d y m ⊆ shortRuns d P y m ∪ I.biUnion U := by
    intro i hi
    obtain ⟨hi,a,ha,hl,hr⟩ := mem_filter.mp hi
    by_cases hn : i ∈ shortRuns d P y m
    · exact mem_union_left _ hn
    refine mem_union_right _ (mem_biUnion.mpr ⟨a,ha,?_⟩)
    have hi' := mem_sdiff.mpr ⟨hi,hn⟩
    rcases le_total (y i) (a*d) with h|h
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr
        ⟨hi',hl,by linarith only [h]⟩))
    rcases le_total (y i) (a*d+d) with h'|h'
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hi',h,h'⟩))
    exact mem_union_right _ (mem_filter.mpr ⟨hi',h',by linarith only [hr]⟩)
  refine (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add_left ?_ _))
  exact card_biUnion_le.trans ((sum_le_sum (fun a _ => hu a)).trans_eq (by simp [mul_comm]))

theorem Route.rampStarts_le (hy : Route S 0 r y m) (I : Finset ℕ) {d : ℝ} (_hd : 0 < d) (P : ℕ) :
    (rampStarts I d y m).card ≤ (shortRuns d P y m).card + 4*(P+1)*I.card := by
  exact (hy.rampStarts_three_le I d P).trans (by gcongr; norm_num)

end OracleCount.GridCone
