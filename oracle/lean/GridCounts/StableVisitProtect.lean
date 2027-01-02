module
public import GridCounts.StableVisitPartnerRate
import Mathlib.Tactic

/-! # Protecting just the heights of a pair of anchor codes

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
The initial time has fixed relative height zero. The two final
times may coincide. A code with j bins needs at most j protected sites.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {k j m : ℕ} {u t K : ℝ} {P : Finset (Fin k)} {S : Set (Fin k)} {z : Fin k → ℝ}

def visitProtect (u : ℝ) (f : Fin j → Fin k) : Finset (Fin k) :=
  univ.filter fun i => ∃ n < j, decodeWidth u f (n+1) = u*(i.val+1:ℕ)

theorem visitProtect_card (hu : 0 < u) (f : Fin j → Fin k) :
    (visitProtect u f).card ≤ j := by
  let U (n : ℕ) := univ.filter fun i : Fin k => decodeWidth u f (n+1) = u*(i.val+1:ℕ)
  have hs : visitProtect u f ⊆ (range j).biUnion U := by
    intro i hi
    obtain ⟨hi,n,hn,he⟩ := mem_filter.mp hi
    exact mem_biUnion.mpr ⟨n,mem_range.mpr hn,mem_filter.mpr ⟨hi,he⟩⟩
  have hc (n : ℕ) : (U n).card ≤ 1 := by
    refine card_le_one.mpr ?_
    intro i hi l hl
    have h := mul_left_cancel₀ hu.ne' ((mem_filter.mp hi).2.symm.trans (mem_filter.mp hl).2)
    exact Fin.ext (Nat.succ.inj (Nat.cast_injective (R:=ℝ) h))
  exact (card_le_card hs).trans (card_biUnion_le.trans ((sum_le_sum fun n _ => hc n).trans_eq
    (by simp)))

theorem visitProtect_iff (hu : 0 < u) (f : Fin j → Fin k) :
    visitOutside u S (decodeWidth u f) j ↔ ∀ i ∈ visitProtect u f, i ∉ S := by
  constructor
  · intro h i hi hs
    obtain ⟨_,n,hn,he⟩ := mem_filter.mp hi
    exact h _ hn i hs he
  intro h n hn i hi he
  cases n with
  | zero =>
    have hp : 0 < u*(i.val+1:ℕ) := by positivity
    simp only [decodeWidth,range_zero,sum_empty] at he
    exact hp.ne he
  | succ n => exact h i (mem_filter.mpr ⟨mem_univ _,n,hn,he⟩) hi

theorem visitAnchorList_sub (S : Set (Fin k)) (u t K : ℝ) (j : ℕ) (z : Fin k → ℝ) :
    visitAnchorList u t K S j z ⊆ visitAnchorList u t K ∅ j z := by
  intro f hf
  obtain ⟨hm,hr,_⟩ := mem_filter.mp hf
  exact mem_filter.mpr ⟨hm,hr,fun _ _ _ h => h.elim⟩

theorem visitAnchorList_protect (hu : 0 < u) {f : Fin j → Fin k}
    (hf : f ∈ visitAnchorList u t K ∅ j z) (hs : ∀ i ∈ visitProtect u f, i ∉ S) :
    f ∈ visitAnchorList u t K S j z :=
  mem_filter.mpr ⟨(mem_filter.mp hf).1,(mem_filter.mp hf).2.1,(visitProtect_iff hu _).mpr hs⟩

end OracleCount.GridCone
