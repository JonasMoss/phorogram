module
public import GridCounts.StableVisitLayout
import Mathlib.Tactic

/-! # The exchange bound on all the chosen blocks

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Alignment needs only the four anchor knots per block. The common
candidate bound is multiplied by the number of blocks.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {k j m : ℕ} {A : VisitLayout k} {u D K J H κ v L : ℝ} {x y : ℕ → ℝ}
    {p : Path × Path} {a c : ℕ → Fin k}

def VisitLayout.spans (A : VisitLayout k) (u : ℝ) (a c : ℕ → Fin k) (x : ℕ → ℝ) (j : ℕ) :=
  ∀ i ∈ A.blocks, ∃ l h, visitSpan A.b A.N A.r i x j l h ∧
    x l = visitTime u (a i) ∧ x h = visitTime u (c i)

theorem VisitLayout.aligned (p : Path × Path)
    (hx : A.spans u A.a A.c x j) (hy : A.spans u A.d A.e y m) :
    let T := A.scheme u
    let w := visitHeights (lineSteps k 0 u p)
    visitAlignedMany u A.b A.N A.r (linePath p) x j y m A.blocks T.sites (T.left w) (T.right w) := by
  intro T w n hn
  change n ∈ A.sites u at hn
  let i := A.index u n
  have hi : i ∈ A.blocks := hn.1
  obtain ⟨l,h,hs,hl,hh⟩ := hx i hi
  obtain ⟨r,s,ht,hr,hs'⟩ := hy i hi
  have h₀ : n ∈ A.group u ⟨i,hi⟩ := ⟨hn,rfl⟩
  refine ⟨i,hi,?_,?_⟩
  · change visitCenter _ _ _ _ _ _ _ _ (A.center u A.a A.c w n)
    rw [center_group h₀]
    exact visitAnchorChord_center p hs hl hh
      ⟨hl.trans_le hn.2.2.1.1.le,hn.2.2.1.2.le.trans_eq hh.symm⟩
  change visitCenter _ _ _ _ _ _ _ _ (A.center u A.d A.e w n)
  rw [center_group h₀]
  exact visitAnchorChord_center p ht hr hs'
    ⟨hr.trans_le hn.2.2.2.1.le,hn.2.2.2.2.le.trans_eq hs'.symm⟩

theorem VisitLayout.fits (hx : A.spans u A.a A.c x j) (hy : A.spans u A.d A.e y m)
    (hr : ∀ i ∈ A.blocks, visitReady u A.b A.N A.r (linePath p) D K J H κ x j y m i) :
    (A.scheme u).fits u D K (A.blocks.card*J) H κ (lineSteps k 0 u p) :=
  ⟨p,A.b,A.N,A.r,x,y,j,m,A.blocks,J,rfl,le_rfl,hr,aligned p hx hy⟩

end OracleCount.GridCone
