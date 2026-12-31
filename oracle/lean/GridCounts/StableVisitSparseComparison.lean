module
public import GridCounts.StableVisitReturnTest
public import GridCounts.StableVisitLongComparison
import Mathlib.Tactic

/-! # A common bound for every allowed subdivision

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Either direction can use the same reference tests. The price, cut
and mark bounds are independent of the choice of ends.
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
    {s B F : ℝ} {Z₀ Z : Finset ℝ}


/-- The return bound holds on the whole subdivision, including pieces
that contribute neither a long end nor a nonzero difference. -/
def VisitWitness.sparseEnds
    (X : VisitWitness (A.scheme u) (A.group u) u D D K v T (lineSteps k 0 u p) P)
    (Y : VisitWitness (A.scheme u) (A.group u) u D D K v T (lineSteps k 0 u w) R)
    (b σ M F η N G B E : ℝ) : Prop :=
  (∀ Z, X.left.endBound Y.right Z F G ∧ Y.right.endBound X.left Z F G) ∧
  ∃ Z₀ : Finset ℝ, (Z₀.card:ℝ) < b ∧ X.agree Y Z₀ ∧
    ∀ Z, X.refines Y Z₀ Z → (Z.card:ℝ) ≤ b →
      visitLongEnds (linePath Y.p) X.left Y.right Z σ M F η N ∧
      (∑ i, ((visitReturns (linePath p) B 0 X.left Y.right Z i).card:ℝ)) ≤ E

theorem VisitWitness.sparse_ends {e N E : ℝ}
    (hX : X.completeAt β) (hY : Y.completeAt β)
    (h : X.longEnds Y b σ M F η N)
    (hf : ∀ Z, X.left.endBound Y.right Z F G ∧ Y.right.endBound X.left Z F G)
    (hs : 0 < s) (hu : 0 < u) (hb : (Fintype.card ↥A.blocks:ℝ) ≤ b)
    (hP : (P.card:ℝ) ≤ C) (hR : (R.card:ℝ) ≤ C) (hF : 0 ≤ F)
    (hcost : 2*b*(4*B^2/s) + |β| *(2*C) ≤ d)
    (ht : visitReturnTest (k:=k) hu B s d e p) (he : e + (e + (G + F*(4*b))) ≤ E) :
    X.sparseEnds Y b σ M F η N G B E := by
  obtain ⟨Z₀,h₀,ha,hh⟩ := h
  refine ⟨hf,Z₀,h₀,ha,?_⟩
  intro Z hz hc
  exact ⟨hh Z hz hc,(returns_le hX hY ha hz.1 hs hu hb hc hP hR hF (hf Z).2 hcost ht).trans he⟩

def visitSparseComparison (k : ℕ) [NeZero k] (u D K J H κ v T C b σ M η β F N G B E : ℝ)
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
      (X.sparseEnds Y b σ M F η N G B E ∨ Y.sparseEnds X b σ M F η N G B E)

theorem visitBothComparison.sparse_ends [NeZero k] {N e E : ℝ}
    (h : visitBothComparison k u D K J H κ v T C b σ (32*F*(M+1)) η β F G p w)
    (hu : 0 < u) (hσ : |σ| ≤ 1) (hM : 0 ≤ M) (hF : 1 ≤ F) (hη : 0 ≤ η)
    (he : 2*(N+8*G) ≤ T) (hs : 0 < s)
    (hcost : 2*b*(4*B^2/s) + |linePrice u β| *(2*C) ≤ d)
    (ht : visitReturnTest (k:=k) hu B s d e p) (ht' : visitReturnTest (k:=k) hu B s d e w)
    (he' : e + (e + (G + F*(4*b))) ≤ E) :
    visitSparseComparison k u D K J H κ v T C b σ M η β F N G B E p w := by
  obtain ⟨l,r,f,P,R,hb,hP,hR,hf,hg,hp,X,Y,hX,hY,hw⟩ := h
  have hb' : (Fintype.card ↥(visitFlagLayout u D f).blocks:ℝ) ≤ b := by simpa using hb
  refine ⟨l,r,f,P,R,hb,hP,hR,hf,hg,hp,X,Y,hX,hY,?_⟩
  rcases hw with ⟨h,hn⟩|⟨h,hn⟩
  · exact .inl (VisitWitness.sparse_ends hX hY
      (VisitWitness.long_of_both hX hY hu hσ hM hF hη h hn he) hn hs hu hb' hP hR
      (zero_le_one.trans hF) hcost ht he')
  exact .inr (VisitWitness.sparse_ends hY hX
    (VisitWitness.long_of_both hY hX hu hσ hM hF hη h hn he) hn hs hu hb' hR hP
    (zero_le_one.trans hF) hcost ht' he')

end OracleCount.GridCone
