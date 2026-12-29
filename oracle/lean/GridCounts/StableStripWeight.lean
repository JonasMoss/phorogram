module
public import GridCounts.StableStripBridge
import Mathlib.Tactic

/-! # Expanding the weight of a set of contacts

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Index each nonempty subset of contacts by its first member. The
terms at later sites retain their full exponential weight.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


def stripVisits (a c H : ℝ) (I : Finset ℝ) (p : Path × Path) :=
  I.filter fun z => p ∈ stripHit a c H z

def stripWeight (a c H r : ℝ) (I : Finset ℝ) (E : Set (Path × Path)) :=
  E.indicator fun p => (1+r)^(stripVisits a c H I p).card

theorem strip_weights (r : ℝ) (F : Finset ℝ) :
    (1+r)^F.card = 1 + r*∑ z ∈ F, (1+r)^(F.filter fun v => z < v).card := by
  induction F using Finset.induction_on_min with
  | empty => simp
  | insert a F ha ih =>
    have hn : a ∉ F := fun h => (ha a h).false
    have h₁ : ((insert a F).filter fun v => a < v) = F := by
      rw [filter_insert,ite_eq_right (lt_irrefl _),filter_true_of_mem ha]
    have h₂ (z) (hz : z ∈ F) :
        ((insert a F).filter fun v => z < v) = F.filter fun v => z < v := by
      rw [filter_insert,ite_eq_right (ha z hz).not_gt]
    rw [card_insert_of_notMem hn,pow_succ,sum_insert hn,h₁,
      sum_congr (s₁:=F) (s₂:=F) rfl (fun z hz => congrArg (fun G : Finset ℝ =>
        (1+r)^G.card) (h₂ z hz))]
    linarith only [ih]

theorem stripWeight_sum (a c H r : ℝ) (I : Finset ℝ) (E : Set (Path × Path)) (p : Path × Path) :
    stripWeight a c H r I E p = E.indicator (fun _ => (1:ℝ)) p +
      r*∑ z ∈ I, stripWeight a c H r (I.filter fun v => z < v) (E ∩ stripHit a c H z) p := by
  by_cases he : p ∈ E
  · unfold stripWeight
    rw [Set.indicator_of_mem he,Set.indicator_of_mem he,strip_weights]
    congr 2
    unfold stripVisits
    rw [sum_filter]
    refine sum_congr rfl fun z _ => ?_
    by_cases hz : p ∈ stripHit a c H z
    · rw [ite_eq_left hz,Set.indicator_of_mem (show p ∈ E ∩ stripHit a c H z from ⟨he,hz⟩),
        filter_filter,filter_filter]
      simp only [and_comm]
    rw [ite_eq_right hz,Set.indicator_of_notMem (show p ∉ E ∩ stripHit a c H z from fun h => hz h.2)]
  simp [stripWeight,Set.indicator,he]

end OracleCount.GridCone
