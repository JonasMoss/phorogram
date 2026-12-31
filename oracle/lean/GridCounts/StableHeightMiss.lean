module
public import GridCounts.StableHeightEdge
public import GridCounts.StableHeightCount
public import GridCounts.StableSideSites
public import GridCounts.StableMissing
import Mathlib.Tactic

/-! # Missing knots near the rival polygon

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
A missing knot close to the rival chord either has room on both sides
for a profitable split or lies near an endpoint. After the width test,
at most two knots per bin with a close lattice site use the second case.
-/

noncomputable section
@[expose] public section
namespace OracleCount.GridCone

open Finset
open scoped Classical

/-- Bins with an interior lattice site within h of the chord. -/
def sideBins (W : ℝ → ℝ) (u h : ℝ) (y : ℕ → ℝ) (m : ℕ) :=
  (range m).filter fun n => sideContact u (y (n+1)-y n) h W (y n) (y (n+1))

theorem Route.height_miss {x y : ℕ → ℝ} {j m : ℕ} {s h u l r : ℝ} {W : ℝ → ℝ}
    (hx : Route (latticeSites 0 u) l r x j) (hy : Route (latticeSites 0 u) l r y m)
    (hu : 0 < u) (hs : 0 < s) (hh : h ≤ s^2/4) (d : ℝ) :
    (missedKnots x j y m).card ≤ (heightOff W h x j y m).card +
      (deleteExceptions W (2*s) d x j).card + (heightInside W s x j y m).card +
      2*(sideBins W u h y m).card := by
  let K := heightOff W h x j y m ∪ deleteExceptions W (2*s) d x j ∪ heightInside W s x j y m
  let I := missedKnots x j y m \ K
  have hcov : missedKnots x j y m ⊆ K ∪ I := by
    intro i hi
    by_cases hk : i ∈ K
    · exact mem_union_left _ hk
    exact mem_union_right _ (mem_sdiff.mpr ⟨hi,hk⟩)
  refine (card_le_card hcov).trans ((card_union_le _ _).trans (Nat.add_le_add
    ((card_union_le _ _).trans (Nat.add_le_add (card_union_le _ _) le_rfl))
    (hx.height_ends hy hs I _ ?_)))
  intro i hi
  obtain ⟨hi,hk⟩ := mem_sdiff.mp hi
  obtain ⟨n,hn,hl,hr⟩ := hy.missing_bracket hx hi
  have hij := (mem_filter.mp hi).2.1
  have hi' : i ∈ range (j-1) := mem_range.mpr (by omega)
  have hw : 2*s < x (i+1)-x i := lt_of_not_ge fun hle =>
    hk (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hi',Or.inl hle⟩)))
  have he : |W (x (i+1)) - splitChord W (x (i+1)) (y n) (y (n+1))| ≤ h :=
    le_of_not_gt fun hgt => hk (mem_union_left _ (mem_union_left _
      (mem_filter.mpr ⟨hi',n,hn,hl,hr,hgt⟩)))
  refine ⟨hij,hw.le,n,?_,hn,hl,hr,?_⟩
  · have hz := hx.mem (i+1) (by omega)
    have h₁ := lattice_sep 0 hu _ (hy.mem n hn.le) _ hz hl
    have h₂ := lattice_sep 0 hu _ hz _ (hy.mem _ hn) hr
    exact mem_filter.mpr ⟨mem_range.mpr hn,le_rfl,x (i+1),
      ⟨hz,by constructor <;> linarith only [h₁,h₂]⟩,he⟩
  · by_contra! he'
    exact hk (mem_union_right _ (mem_filter.mpr
      ⟨hi',by linarith only [hw,hs],n,hn,he'.1,he'.2,he.trans hh⟩))

end OracleCount.GridCone
