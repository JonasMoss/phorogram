module
public import GridCounts.StableStripMany
public import GridCounts.StableRimSites
public import GridCounts.StableEraseMeas
import Mathlib.Tactic

/-! # Sites near an endpoint on a family of edges

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Keep the horizontal and vertical cutoffs separate. Omit the first bin, whose increment gives the initial slope in the path count.
-/

open Real Set MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {u : ℝ}

def rimGrid (hu : 0 < u) (s b c : ℝ) :=
  (stripGrid hu b c).filter fun z => z-b ≤ s ∨ c-z ≤ s

def rimPoints (hu : 0 < u) (s H : ℝ) (W : ℝ → ℝ) (b c : ℝ) :=
  (rimGrid hu s b c).filter fun z => |W z - splitChord W z b c| ≤ H

def rimPool (hu : 0 < u) (s H : ℝ) (W : ℝ → ℝ) (E : Finset (ℝ × ℝ)) :=
  (E.filter fun e => e.1 ≠ 0).biUnion fun e => rimPoints hu s H W e.1 e.2

def rimTotal (hu : 0 < u) (s H : ℝ) (W : ℝ → ℝ) (x : ℕ → ℝ) (j : ℕ) :=
  ∑ i ∈ Finset.range (j-1), (rimPoints hu s H W (x (i+1)) (x (i+2))).card

/-- A deterministic subset of the edges, fixed by the edge set of the route. -/
abbrev RimChoice :=
  {sel : Finset (ℝ × ℝ) → Finset (ℝ × ℝ) // ∀ E, sel E ⊆ E}

def rimFull : RimChoice := ⟨id, fun _ => Finset.Subset.refl _⟩

def rimSource (hu : 0 < u) (r s H H' B z : ℝ) (W : ℝ → ℝ)
    (sel : RimChoice := rimFull) : Prop :=
  z ∈ latticeSites 0 u ∩ Ioo 0 r ∧
    ∀ ⦃x j⦄, Route (latticeSites 0 u) 0 r x j →
      BestPath (latticeSites 0 u) (fee W id 0) x j →
        z ∈ rimPool hu s H W (sel.1 (routeEdges x j)) ∧
        ((rimPool hu s H' W (sel.1 (routeEdges x j))).card:ℝ) ≤ B

def rimTarget (hu : 0 < u) (r s H' B z : ℝ) (W : ℝ → ℝ)
    (sel : RimChoice := rimFull) : Prop :=
  ∀ ⦃x j⦄, Route (latticeSites 0 u) 0 r x j →
    BestPath (latticeSites 0 u) (fee W id 0) x j →
      UsesSite x j z ∨ (z ∈ rimPool hu s H' W (sel.1 (routeEdges x j)) ∧
        ((rimPool hu s H' W (sel.1 (routeEdges x j))).card:ℝ) ≤ B)

end OracleCount.GridCone
