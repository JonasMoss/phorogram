module
public import GridCounts.StableVisitOnePair
public import GridCounts.StableVisitBothPieces
public import GridCounts.StableVisitLargeComparison
import Mathlib.Tactic

/-! # Removing one-sided pieces in the profitable direction

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Use the two ordered pairs of samples on a common good event. The
choice of direction already works for every allowed trimming.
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

theorem VisitWitness.paired_both
    (hX : X.completeAt (linePrice u β)) (hY : Y.completeAt (linePrice u β))
    (hu : 0 < u) (hκ : 0 < κ) (hβ : |β| ≤ a) (hr : 0 < r) (hd : 0 < d)
    (hW : 4*D^2+2*κ*√u ≤ W) (hb : (Fintype.card ↥A.blocks:ℝ) ≤ b)
    (hp : (A.scheme u).partners D b (lineSteps k 0 u p) (lineSteps k 0 u w) P R)
    (hf : (A.scheme u).fits u D K J H κ (lineSteps k 0 u p))
    (hg : (A.scheme u).fits u D K J H κ (lineSteps k 0 u w))
    (h₁ : visitPairOpt k u β a r (2*κ*√u) W t d G p w)
    (h₂ : visitPairOpt k u β a r (2*κ*√u) W t d G w p)
    (hσ : |σ| ≤ 1) (hM : 0 ≤ M) (hη : 0 ≤ η) (hP : (P.card:ℝ) ≤ C) (hR : (R.card:ℝ) ≤ C)
    (he : T + 2*visitOneLoss G r t d b ≤ 3*T-(T+b)-4*b*M-η*(2*C))
    (h : X.largeRemainder Y b σ (3*T-(T+b))) :
    X.bothPieces Y b σ M η T ∧
      ∀ Z, X.left.endBound Y.right Z ((1+2*(3*r)*t^2/d)*2) (G+G/2) ∧
        Y.right.endBound X.left Z ((1+2*(3*r)*t^2/d)*2) (G+G/2) := by
  refine ⟨?_,end_pair hX hY hu hκ hβ hr hd hW hp hf hg h₁ h₂⟩
  have hl := X.large_pieces Y h hb hP hR hM hη
  refine X.both_pieces Y hl hσ hM (fun Z hz => ?_) (fun Z hz => ?_) he
  · exact (one_pair hX hY hu hκ hβ hr hd hW hb hp hf hg h₁ h₂ hz).1
  exact (one_pair hX hY hu hκ hβ hr hd hW hb hp hf hg h₁ h₂ hz).2

def visitBothComparison (k : ℕ) [NeZero k] (u D K J H κ v T C b σ M η β F G : ℝ)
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
      ((X.bothPieces Y b σ M η T ∧ ∀ Z, X.left.endBound Y.right Z F G ∧ Y.right.endBound X.left Z F G) ∨
       (Y.bothPieces X b σ M η T ∧ ∀ Z, Y.left.endBound X.right Z F G ∧ X.right.endBound Y.left Z F G))

theorem visitCompared.both_pieces [NeZero k]
    (h : visitCompared k u D K J H κ v T C b σ (3*T) β p w)
    (hu : 0 < u) (hκ : 0 < κ) (hβ : |β| ≤ a) (hr : 0 < r) (hd : 0 < d)
    (hW : 4*D^2+2*κ*√u ≤ W) (hσ : |σ| ≤ 1) (hM : 0 ≤ M) (hη : 0 ≤ η)
    (h₁ : visitPairOpt k u β a r (2*κ*√u) W t d G p w)
    (h₂ : visitPairOpt k u β a r (2*κ*√u) W t d G w p)
    (he : T + 2*visitOneLoss G r t d b ≤ 3*T-(T+b)-4*b*M-η*(2*C)) :
    visitBothComparison k u D K J H κ v T C b σ M η β ((1+2*(3*r)*t^2/d)*2) (G+G/2) p w := by
  obtain ⟨l,r',f,P,R,hb,hP,hR,hf,hg,hp,X,Y,hX,hY,_,_,hw⟩ := h
  have hb' : (Fintype.card ↥(visitFlagLayout u D f).blocks:ℝ) ≤ b := by simpa using hb
  refine ⟨l,r',f,P,R,hb,hP,hR,hf,hg,hp,X,Y,hX,hY,?_⟩
  rcases hw with h|h
  · exact .inl (VisitWitness.paired_both hX hY hu hκ hβ hr hd hW hb' hp hf hg h₁ h₂
      hσ hM hη hP hR he h)
  exact .inr (VisitWitness.paired_both hY hX hu hκ hβ hr hd hW hb' hp.symm hg hf h₂ h₁
    hσ hM hη hR hP he h)

end OracleCount.GridCone
