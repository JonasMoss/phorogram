module
public import GridCounts.StableVisitCertified
public import GridCounts.StableVisitOppositeTransfer
import Mathlib.Tactic

/-! # Enlarging an exchange record without changing either path

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
The additional marks need not be knots. The recorded competitor
keeps its full route and its original comparison on every section.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {k l r j m P i n₀ : ℕ} {u D K L : ℝ} {x y : ℕ → ℝ}
    {J H κ n e v T β : ℝ} {p : Path × Path} {a : VisitFlag k l r}
    {t d ρ C σ N B c K₀ ε s b τ : ℝ} {U V : Finset (Fin k)}


theorem VisitSections.marked.mono {ι : Type} {X : VisitSections ι}
    {z A : Fin k → ℝ} {F : ι → Set (Fin k)}
    (h : X.marked u D B C F U A z) (hs : U ⊆ V) :
    X.marked u D B C F V A z := by
  refine ⟨h.1,fun i => ?_⟩
  obtain ⟨ha,hb,hc,hd,hm⟩ := h.2 i
  refine ⟨ha,hb,hc,hd,?_⟩
  intro n hl hr
  obtain ⟨l,hl,he⟩ := hm n hl hr
  exact ⟨l,hs hl,he⟩

variable {A : VisitLayout k}
    {X : VisitWitness (A.scheme u) (A.group u) u D D K v T (lineSteps k 0 u p) U}

def VisitWitness.enlarge
    (X : VisitWitness (A.scheme u) (A.group u) u D D K v T (lineSteps k 0 u p) U) (hs : U ⊆ V) :
    VisitWitness (A.scheme u) (A.group u) u D D K v T (lineSteps k 0 u p) V :=
  { X with markLeft := X.markLeft.mono hs, markRight := X.markRight.mono hs }

theorem VisitWitness.completeAt.enlarge (hX : X.completeAt β) (hs : U ⊆ V) :
    (X.enlarge hs).completeAt β :=
  ⟨hX.sample,hX.pos,hX.routeLeft,hX.routeRight,hX.bestRight,hX.innerLeft,hX.innerRight,
    hX.centerLeft,hX.centerRightSharp⟩

variable [NeZero k]

/-- Both tolerances are in physical units. The number τ bounds the
total number of exceptional bins. -/
def VisitWitness.extra (hu : 0 < u) (a : VisitFlag k l r)
    (X : VisitWitness ((visitFlagLayout u D a).scheme u) ((visitFlagLayout u D a).group u)
      u D D K v T (lineSteps k 0 u p) U) (s b τ : ℝ) (n₀ : ℕ) : Prop :=
  (visitFlagLayout u D a).clear u ∧
  visitOppositeMarks hu D s n₀ a X.right.x X.right.j (visitOrigin p) ⊆ U ∧
  ((visitOppositeFaults hu D b s n₀ a X.right.x X.right.j (visitOrigin p)).card:ℝ) < τ

def visitExtraCertified (hu : 0 < u) (t D K J H κ v T ρ C σ B β s b τ : ℝ) (n₀ : ℕ)
    (a : VisitFlag k l r) (p : Path × Path) (U : Finset (Fin k)) : Prop :=
  let A := visitFlagLayout u D a
  let z := lineSteps k 0 u p
  let F := visitAnchorList u t (ρ/21) ∅ l z
  let G := visitAnchorList u t (ρ/21) ∅ r z
  (U.card:ℝ) ≤ C*t ∧ (a.1 ∈ F ∧ a.2.1 ∈ G ∧ (F.card:ℝ) ≤ exp (ρ*t) ∧
    (G.card:ℝ) ≤ exp (ρ*t)) ∧ (A.scheme u).fits u D K J H κ z ∧
    ∃ X : VisitWitness (A.scheme u) (A.group u) u D D K v T z U,
      X.completeAt (linePrice u β) ∧ B ≤ σ*(X.left.total-X.right.total) ∧
      X.extra hu a s b τ n₀

end OracleCount.GridCone
