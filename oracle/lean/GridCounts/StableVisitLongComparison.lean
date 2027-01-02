module
public import GridCounts.StableVisitEndSelect
public import GridCounts.StableVisitBothComparison
import Mathlib.Tactic

/-! # One direction for all subdivisions

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Keep the same samples and the same affine height identity. Only
the selected disjoint ends can vary with the additional cuts.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {k : ℕ} {A : VisitLayout k} {u D K J H κ v T b β a r W d G t M η σ C : ℝ}
    {p w : Path × Path} {P R : Finset (Fin k)}
    {X : VisitWitness (A.scheme u) (A.group u) u D D K v T (lineSteps k 0 u p) P}
    {Y : VisitWitness (A.scheme u) (A.group u) u D D K v T (lineSteps k 0 u w) R}

def visitLongComparison (k : ℕ) [NeZero k] (u D K J H κ v T C b σ M η β F N : ℝ)
    (p w : Path × Path) : Prop :=
  ∃ (l r : ℕ) (a : VisitFlag k l r) (U V : Finset (Fin k)),
    let A := visitFlagLayout u D a
    let z := lineSteps k 0 u p
    let z' := lineSteps k 0 u w
    (A.blocks.card:ℝ) ≤ b ∧ (U.card:ℝ) ≤ C ∧ (V.card:ℝ) ≤ C ∧
    (A.scheme u).fits u D K J H κ z ∧ (A.scheme u).fits u D K J H κ z' ∧
    (A.scheme u).partners D b z z' U V ∧
    ∃ (X : VisitWitness (A.scheme u) (A.group u) u D D K v T z U)
      (Y : VisitWitness (A.scheme u) (A.group u) u D D K v T z' V),
      X.completeAt (linePrice u β) ∧ Y.completeAt (linePrice u β) ∧
      (X.longEnds Y b σ M F η N ∨ Y.longEnds X b σ M F η N)

theorem visitBothComparison.long_ends [NeZero k] {F N : ℝ}
    (h : visitBothComparison k u D K J H κ v T C b σ (32*F*(M+1)) η β F G p w)
    (hu : 0 < u) (hσ : |σ| ≤ 1) (hM : 0 ≤ M) (hF : 1 ≤ F) (hη : 0 ≤ η)
    (he : 2*(N+8*G) ≤ T) :
    visitLongComparison k u D K J H κ v T C b σ M η β F N p w := by
  obtain ⟨l,r,f,P,R,hb,hP,hR,hf,hg,hp,X,Y,hX,hY,hw⟩ := h
  refine ⟨l,r,f,P,R,hb,hP,hR,hf,hg,hp,X,Y,hX,hY,?_⟩
  rcases hw with ⟨h,hn⟩|⟨h,hn⟩
  · exact .inl (VisitWitness.long_of_both hX hY hu hσ hM hF hη h hn he)
  exact .inr (VisitWitness.long_of_both hY hX hu hσ hM hF hη h hn he)

end OracleCount.GridCone
