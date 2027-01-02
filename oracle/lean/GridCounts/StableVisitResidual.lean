module
public import GridCounts.StableVisitRegionInterval
public import GridCounts.StableVisitRegionTrim
import Mathlib.Tactic

/-! # The signed contribution of a component

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
On a component containing vertices of both paths, one extra vertex
on each side cancels. A component with vertices on just one path
keeps all of them.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {R : ℕ → ℕ → Prop} {X Y : Finset ℕ} {a b c d : ℕ} {z : ℝ}

def visitVertexGap (X Y : Finset ℕ) : ℝ := (X.card:ℝ) - Y.card

/-- Count both unmatched ends, or the whole component if a path
has no knot there. Both choices keep the sign. -/
def visitResidual (R : ℕ → ℕ → Prop) (X Y : Finset ℕ) (z : ℝ) : Prop :=
  ((X = ∅ ∨ Y = ∅) ∧ z = visitVertexGap X Y) ∨
  ∃ a b c d l h r t, X = Finset.Icc a b ∧ Y = Finset.Icc c d ∧
    visitTrim R a b c d l h r t ∧ z = visitGapBins a l c r + visitGapBins h b t d

theorem visitResidual.single (h : visitResidual R X Y z) (he : ¬(X.Nonempty ∧ Y.Nonempty)) :
    z = visitVertexGap X Y := by
  rcases h with ⟨_,h⟩|⟨a,b,c,d,l,h,r,t,rfl,rfl,ht,_⟩
  · exact h
  obtain ⟨ha,hl,hb,hc,hr,hd,_⟩ := ht
  exact (he ⟨⟨a,mem_Icc.mpr ⟨le_rfl,by omega⟩⟩,⟨c,mem_Icc.mpr ⟨le_rfl,by omega⟩⟩⟩).elim

theorem visitResidual.both (h : visitResidual R X Y z) (he : X.Nonempty ∧ Y.Nonempty) :
    ∃ a b c d l h r t, X = Finset.Icc a b ∧ Y = Finset.Icc c d ∧
      visitTrim R a b c d l h r t ∧ z = visitGapBins a l c r + visitGapBins h b t d :=
  h.resolve_left fun ht => ht.1.elim he.1.ne_empty he.2.ne_empty

theorem visitVertexGap_eq (hab : a ≤ b) (hcd : c ≤ d)
    (hx : X = Finset.Icc a b) (hy : Y = Finset.Icc c d) :
    visitVertexGap X Y = visitGapBins a b c d := by
  rw [visitVertexGap,hx,hy,Nat.card_Icc,Nat.card_Icc,
    show b+1-a = b-a+1 by omega,show d+1-c = d-c+1 by omega,visitGapBins]
  push_cast
  ring

theorem visit_residual_exists {x y : ℕ → ℝ} {Z : Finset ℝ} {s : VisitRegion Z}
    {j m : ℕ} {S : Set ℝ} {L U L' U' : ℝ}
    (hx : Route S L U x j) (hy : Route S L' U' y m) (hb : b ≤ j) (hd : d ≤ m)
    (R : ℕ → ℕ → Prop) :
    ∃ z, visitResidual R (visitPiece Z x a b s) (visitPiece Z y c d s) z := by
  rcases (visitPiece Z x a b s).eq_empty_or_nonempty with h|h
  · exact ⟨_,Or.inl ⟨Or.inl h,rfl⟩⟩
  rcases (visitPiece Z y c d s).eq_empty_or_nonempty with h'|h'
  · exact ⟨_,Or.inl ⟨Or.inr h',rfl⟩⟩
  obtain ⟨e,f,_,hef,_,hx'⟩ := visitPiece.interval hx hb h
  obtain ⟨g,k,_,hgk,_,hy'⟩ := visitPiece.interval hy hd h'
  obtain ⟨l,h,r,t,ht⟩ := visit_trim R hef hgk
  exact ⟨_,Or.inr ⟨e,f,g,k,l,h,r,t,hx',hy',ht,rfl⟩⟩

end OracleCount.GridCone
