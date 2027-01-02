module
public import GridCounts.StableVisitHighEnds
import Mathlib.Tactic

/-! # Using two count estimates at different tolerances

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Apply the coarser estimate to the inner vertices on the selected
ends. Only the finer estimate enters the loss for low returns on
pieces with no reference knot between their extreme returns.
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
    {N N' F' G' E ζ : ℝ}


def VisitWitness.highEnds
    (X : VisitWitness (A.scheme u) (A.group u) u D D K v T (lineSteps k 0 u p) P)
    (Y : VisitWitness (A.scheme u) (A.group u) u D D K v T (lineSteps k 0 u w) R)
    (b σ M F' η F ζ B N E : ℝ) : Prop :=
  ∃ Z₀ : Finset ℝ, (Z₀.card:ℝ) < b ∧ X.agree Y Z₀ ∧
    ∀ Z, X.refines Y Z₀ Z → (Z.card:ℝ) ≤ b →
      visitHighEnds (linePath p) (linePath w) X.left Y.right Z σ M F' η F ζ B N ∧
      (∑ i, ((visitReturns (linePath p) B 0 X.left Y.right Z i).card:ℝ)) ≤ E

theorem VisitWitness.high_ends
    (hX : X.completeAt β) (hY : Y.completeAt β)
    (h : X.sparseEnds Y b σ M F' η N' G' B E)
    (hb : (Fintype.card ↥A.blocks:ℝ) ≤ b) (hσ : |σ| ≤ 1)
    (hF : 1 ≤ F) (hζ : 0 < ζ)
    (hf : ∀ Z, X.left.endBound Y.right Z F G ∧ Y.right.endBound X.left Z F G)
    (he : N + (2*(3*G+F*(20*b+2*E)) + (4*F/ζ)*E) ≤ N') :
    X.highEnds Y b σ M F' η F ζ B N E := by
  obtain ⟨_,Z₀,h₀,ha,hh⟩ := h
  refine ⟨Z₀,h₀,ha,?_⟩
  intro Z hz hc
  obtain ⟨hl,ht⟩ := hh Z hz hc
  rw [hY.sample] at hl
  exact ⟨hl.high hσ hX.routeLeft hY.routeRight Y.markRight.1
    (fun i => (X.markLeft.2 i).2.1) (fun i => (Y.markRight.2 i).2.1)
    hb hc hF hζ (hf Z).1 (hf Z).2 ht he,ht⟩

def visitHighComparison (k : ℕ) [NeZero k] (u D K J H κ v T C b σ M η β F' F ζ B N E : ℝ)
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
      (X.highEnds Y b σ M F' η F ζ B N E ∨ Y.highEnds X b σ M F' η F ζ B N E)

theorem visitSparseComparison.high_ends [NeZero k]
    (h : visitSparseComparison k u D K J H κ v T C b σ M η β F' N' G' B E p w)
    (hu : 0 < u) (hκ : 0 < κ) (hβ : |β| ≤ a) (hr : 0 < r) (hd : 0 < d)
    (hW : 4*D^2+2*κ*√u ≤ W) (hσ : |σ| ≤ 1) (hζ : 0 < ζ) (hF : 1 ≤ F)
    (h₁ : visitPairOpt k u β a r (2*κ*√u) W t d G p w)
    (h₂ : visitPairOpt k u β a r (2*κ*√u) W t d G w p)
    (hf' : F = (1+2*(3*r)*t^2/d)*2)
    (he : N + (2*(3*(G+G/2)+F*(20*b+2*E)) + (4*F/ζ)*E) ≤ N') :
    visitHighComparison k u D K J H κ v T C b σ M η β F' F ζ B N E p w := by
  obtain ⟨l,r',f,P,R,hb,hP,hR,hf,hg,hp,X,Y,hX,hY,hw⟩ := h
  have hb' : (Fintype.card ↥(visitFlagLayout u D f).blocks:ℝ) ≤ b := by simpa using hb
  refine ⟨l,r',f,P,R,hb,hP,hR,hf,hg,hp,X,Y,hX,hY,?_⟩
  subst F
  rcases hw with h|h
  · exact .inl (VisitWitness.high_ends hX hY h hb' hσ hF hζ
      (VisitWitness.end_pair hX hY hu hκ hβ hr hd hW hp hf hg h₁ h₂) he)
  exact .inr (VisitWitness.high_ends hY hX h hb' hσ hF hζ
    (VisitWitness.end_pair hY hX hu hκ hβ hr hd hW hp.symm hg hf h₂ h₁) he)

end OracleCount.GridCone
