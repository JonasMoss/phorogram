module
public import GridCounts.StableVisitBoundedComparison
public import GridCounts.StableVisitDisjointEnds
import Mathlib.Tactic

/-! # Separate the two runs on one of the paired samples

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Use the same comparison witnesses and cuts. The separated strips
are on the sample with the zero-price reference optimum.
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
    {ρ K₀ η₀ M₀ : ℝ} {n : ℕ}

def VisitWitness.disjointAt
    (X : VisitWitness (A.scheme u) (A.group u) u D D K v T (lineSteps k 0 u p) P)
    (Y : VisitWitness (A.scheme u) (A.group u) u D D K v T (lineSteps k 0 u w) R)
    (σ M F η B E t d H : ℝ) (n : ℕ) (Z : Finset ℝ) : Prop :=
  (Z.card:ℝ) ≤ 12*E ∧ X.agree Y Z ∧
    X.left.pieceWidths Z n t d H ∧ Y.right.pieceWidths Z n t d H ∧
    (∀ i, visitReturns (linePath p) B 0 X.left Y.right Z i = ∅) ∧
    visitDisjointEnds (linePath p) (linePath w) X.left Y.right Z σ M F η B (n*H/t^2) T

def VisitWitness.disjointEnds
    (X : VisitWitness (A.scheme u) (A.group u) u D D K v T (lineSteps k 0 u p) P)
    (Y : VisitWitness (A.scheme u) (A.group u) u D D K v T (lineSteps k 0 u w) R)
    (σ M F η B E t d H : ℝ) (n : ℕ) : Prop :=
  ∃ Z : Finset ℝ, X.disjointAt Y σ M F η B E t d H n Z

theorem VisitWitness.disjoint_at
    (hX : X.completeAt β) (hY : Y.completeAt β)
    (h : X.boundedAt Y σ M F η B E t d H n Z)
    (ht : 0 < t) (hD : 0 < H) (hF : 1 ≤ F) (hM : 4*F ≤ M)
    (hσ : |σ| ≤ 1) (hB : 8*(n*H/t^2)^2 ≤ B) :
    X.disjointAt Y σ M F η B E t d H n Z := by
  obtain ⟨hz,ha,h₁,h₂,hl,⟨hb,G,hg,he⟩,hh⟩ := h
  have ho := X.refBest
  rw [hX.sample] at ho
  refine ⟨hz,ha,h₁,h₂,hl,hh.disjoint hX.routeLeft hY.routeRight ho Y.markRight.1
    (fun i => (X.markLeft.2 i).2.1) (fun i => (Y.markRight.2 i).2.1)
    h₁ ht hD hb hz hF hM hσ hB hl hg he ?_⟩
  intro i
  obtain ⟨e,f,h⟩ := ha i.1
  rw [hX.sample,hY.sample] at h
  exact ⟨e,f,fun l hn => h.1 l (mem_Icc.mp (mem_filter.mp hn).1).1
    (mem_Icc.mp (mem_filter.mp hn).1).2 (mem_filter.mp hn).2.1,
    fun l hn => h.2 l (mem_Icc.mp (mem_filter.mp hn).1).1
    (mem_Icc.mp (mem_filter.mp hn).1).2 (mem_filter.mp hn).2.1⟩

theorem VisitWitness.disjoint_ends
    (hX : X.completeAt β) (hY : Y.completeAt β)
    (h : X.boundedEnds Y σ M F η B E t d H n)
    (ht : 0 < t) (hD : 0 < H) (hF : 1 ≤ F) (hM : 4*F ≤ M)
    (hσ : |σ| ≤ 1) (hB : 8*(n*H/t^2)^2 ≤ B) :
    X.disjointEnds Y σ M F η B E t d H n := by
  obtain ⟨Z,h⟩ := h
  exact ⟨Z,VisitWitness.disjoint_at hX hY h ht hD hF hM hσ hB⟩

def visitDisjointComparison (k : ℕ) [NeZero k] (u D K J H κ v T C b σ M η β F B E t d D' : ℝ) (n : ℕ)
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
      (X.disjointEnds Y σ M F η B E t d D' n ∨ Y.disjointEnds X σ M F η B E t d D' n)

theorem visitBoundedComparison.disjoint [NeZero k] {D' : ℝ}
    (h : visitBoundedComparison k u D K J H κ v T C b σ M η β F B E t d D' n p w)
    (ht : 0 < t) (hD : 0 < D') (hF : 1 ≤ F) (hM : 4*F ≤ M)
    (hσ : |σ| ≤ 1) (hB : 8*(n*D'/t^2)^2 ≤ B) :
    visitDisjointComparison k u D K J H κ v T C b σ M η β F B E t d D' n p w := by
  obtain ⟨l,r,f,P,R,hb,hP,hR,hf,hg,hp,X,Y,hX,hY,hw⟩ := h
  refine ⟨l,r,f,P,R,hb,hP,hR,hf,hg,hp,X,Y,hX,hY,?_⟩
  exact hw.imp (fun h => VisitWitness.disjoint_ends hX hY h ht hD hF hM hσ hB)
    (fun h => VisitWitness.disjoint_ends hY hX h ht hD hF hM hσ hB)

end OracleCount.GridCone
