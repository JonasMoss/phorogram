module
public import GridCounts.StableVisitMiddle
import Mathlib.Tactic

/-! # Keeping both unmatched ends, with their signs

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Simultaneously over disjoint pairs of sections, their full count
difference can be replaced by the two end differences up to a
small total error. Only the sections with nonzero error enter the sum.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {ι : Type} [Fintype ι] {a b c d l h r t : ι → ℕ} {R : ι → ℕ → ℕ → Prop}
    {W x : ℕ → ℝ} {u D B C H : ℝ} {V : ℝ → ℝ} {j : ℕ} {S : Set ℝ} {L U : ℝ}

theorem visitMeetBound.trim (hg : visitMeetBound u D B C H V x j) (hC : 0 ≤ C)
    (hx : Route S L U x j)
    (hd : Pairwise (fun i k => Disjoint (Ico (a i) (b i)) (Ico (a k) (b k))))
    (he : ∀ i, visitLinked u D B V x j (R i) (a i) (b i) (c i) (d i))
    (ht : ∀ i, visitTrim (R i) (a i) (b i) (c i) (d i) (l i) (h i) (r i) (t i)) :
    (∑ i, min C |visitGapBins (a i) (b i) (c i) (d i) -
      (visitGapBins (a i) (l i) (c i) (r i) + visitGapBins (h i) (b i) (t i) (d i))|) ≤ H := by
  simp_rw [fun i => (ht i).gap]
  let P (i : ι) := visitGapBins (l i) (h i) (r i) (t i) ≠ 0
  have hm (i : Subtype P) := (he i).middle hx (ht i) i.property
  have hs (i : Subtype P) : Ico (l i) (h i-1+1) ⊆ Ico (a i) (b i) := by
    intro n hn
    have hl := (ht i).1
    have hb := (ht i).2.2.1
    have hi : l i < h i-1 := (hm i).2.1.1
    obtain ⟨hn,hn'⟩ := mem_Ico.mp hn
    exact mem_Ico.mpr ⟨hl.trans hn,by omega⟩
  rw [← Fintype.sum_subtype_add_sum_subtype P]
  have hz (i : {i // ¬ P i}) : visitGapBins (l i) (h i) (r i) (t i) = 0 :=
    not_not.mp i.property
  simp_rw [hz,abs_zero,min_eq_right hC,sum_const_zero,add_zero]
  refine le_trans ?_ (hg (ι:=Subtype P) (a:=fun i => l i) (b:=fun i => h i-1)
    (c:=fun i => r i) (d:=fun i => t i-1)
    (fun i k h => (hd (fun he => h (Subtype.ext he))).mono (hs i) (hs k))
    (fun i => ⟨(hm i).1,(hm i).2.1⟩))
  exact sum_le_sum fun i _ => by rw [(hm i).2.2]; exact le_rfl

end OracleCount.GridCone
