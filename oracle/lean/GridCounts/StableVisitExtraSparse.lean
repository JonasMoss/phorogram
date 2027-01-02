module
public import GridCounts.StableVisitSparseComparison
public import GridCounts.StableVisitExtraCompared
import Mathlib.Tactic

/-! # Retaining both sets of extra marks after the return test

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Use the end estimates at minimum length zero. The final trimming
will be made after the cuts for the enlarged records.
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
    {s b₀ τ B F r₁ a₁ d₁ W₁ A G₁ e ζ : ℝ} {n₀ : ℕ}

def visitExtraSparseComparison (k : ℕ) [NeZero k] (hu : 0 < u) (D K J H κ v T C b σ M η β F N G B E s₀ b₀ τ : ℝ) (n₀ : ℕ)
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
      X.extra hu a s₀ b₀ τ n₀ ∧ Y.extra hu a s₀ b₀ τ n₀ ∧
      (X.sparseEnds Y b σ M F η N G B E ∨ Y.sparseEnds X b σ M F η N G B E)

theorem visitExtraCompared.sparse [NeZero k] {hu : 0 < u} {s₀ : ℝ}
    (h : visitExtraCompared k hu D K J H κ v T C b σ (3*T) β s₀ b₀ τ n₀ p w)
    (hκ : 0 < κ) (hβ : |β| ≤ a) (hr : 0 < r) (hd : 0 < d)
    (hW : 4*D^2+2*κ*√u ≤ W) (hσ : |σ| ≤ 1) (hη : 0 ≤ η)
    (h₁ : visitPairOpt k u β a r (2*κ*√u) W t d G p w)
    (h₂ : visitPairOpt k u β a r (2*κ*√u) W t d G w p)
    (hA : 1 ≤ A) (hA' : A = (1+2*(3*r)*t^2/d)*2)
    (he : T + 2*visitOneLoss G r t d b ≤ 3*T-(T+b)-4*b*(32*A*(0+1))-η*(2*C))
    (hgap : 2*(T/4+8*(G+G/2)) ≤ T) (hs : 0 < s)
    (hcost : 2*b*(4*B^2/s) + |linePrice u β| *(2*C) ≤ ζ)
    (ht : visitReturnTest (k:=k) hu B s ζ G p) (ht' : visitReturnTest (k:=k) hu B s ζ G w)
    (he' : G + (G + (G+G/2 + A*(4*b))) ≤ 5*G) :
    visitExtraSparseComparison k hu D K J H κ v T C b σ 0 η β A (T/4) (G+G/2) B (5*G)
      s₀ b₀ τ n₀ p w := by
  obtain ⟨l,r',f,P,R,hb,hP,hR,hf,hg,hp,X,Y,hX,hY,_,_,hx,hy,hw⟩ := h
  have hb' : (Fintype.card ↥(visitFlagLayout u D f).blocks:ℝ) ≤ b := by simpa using hb
  refine ⟨l,r',f,P,R,hb,hP,hR,hf,hg,hp,X,Y,hX,hY,hx,hy,?_⟩
  have hM : 0 ≤ 32*A*(0+1) := by have := zero_lt_one.trans_le hA; positivity
  subst A
  rcases hw with h|h
  · obtain ⟨h,hn⟩ := VisitWitness.paired_both hX hY hu hκ hβ hr hd hW hb' hp hf hg h₁ h₂
      hσ hM hη hP hR he h
    exact .inl (VisitWitness.sparse_ends hX hY
      (VisitWitness.long_of_both hX hY hu hσ le_rfl hA hη h hn hgap) hn hs hu hb' hP hR
      (zero_le_one.trans hA) hcost ht he')
  obtain ⟨h,hn⟩ := VisitWitness.paired_both hY hX hu hκ hβ hr hd hW hb' hp.symm hg hf h₂ h₁
    hσ hM hη hR hP he h
  exact .inr (VisitWitness.sparse_ends hY hX
    (VisitWitness.long_of_both hY hX hu hσ le_rfl hA hη h hn hgap) hn hs hu hb' hR hP
    (zero_le_one.trans hA) hcost ht' he')

end OracleCount.GridCone
