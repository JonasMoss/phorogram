module
public import GridCounts.StableVisitOneDirection
import Mathlib.Tactic

/-! # Splitting at missed times

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
A component contains every time between any two of its points.
The boundary itself belongs to neither adjacent component.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {Z : Finset ℝ} {x : ℕ → ℝ} {j a b : ℕ} {S : Set ℝ} {L U : ℝ}
  {ι : Type} [Fintype ι] {X : VisitSections ι}

/-- A component is indexed by its set of strictly preceding cuts.
Some subsets index an empty component. -/
abbrev VisitRegion (Z : Finset ℝ) := ↥(Z.powerset)

def visitRegion (Z : Finset ℝ) (z : ℝ) : VisitRegion Z :=
  ⟨Z.filter (· < z),mem_powerset.mpr (filter_subset _ _)⟩

def visitPiece (Z : Finset ℝ) (x : ℕ → ℝ) (a b : ℕ) (r : VisitRegion Z) :=
  (Finset.Icc a b).filter fun n => x n ∉ Z ∧ visitRegion Z (x n) = r

def VisitSections.piece (X : VisitSections ι) (Z : Finset ℝ) (s : ι × VisitRegion Z) :=
  visitPiece Z X.x (X.a s.1) (X.b s.1) s.2

theorem visitRegion.between {l z r : ℝ} (hl : l ≤ z) (hr : z ≤ r)
    (hn : r ∉ Z) (he : visitRegion Z l = visitRegion Z r) :
    z ∉ Z ∧ visitRegion Z z = visitRegion Z l := by
  have he' : Z.filter (· < l) = Z.filter (· < r) := congrArg Subtype.val he
  have h₀ : Z.filter (· < l) = Z.filter (· < z) := by
    refine Subset.antisymm (fun x hx => ?_) (fun x hx => ?_)
    · obtain ⟨hm,h₁⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨hm,h₁.trans_le hl⟩
    rw [he']
    obtain ⟨hm,h₁⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hm,h₁.trans_le hr⟩
  refine ⟨?_,Subtype.ext h₀.symm⟩
  intro hz
  rcases hr.eq_or_lt with rfl|hlt
  · exact hn hz
  have hh : z ∈ Z.filter (· < l) := by
    rw [he']
    exact mem_filter.mpr ⟨hz,hlt⟩
  exact hl.not_gt (mem_filter.mp hh).2

end OracleCount.GridCone
