module
public import GridCounts.StableSlideReturnCount
public import GridCounts.StableMissing
import Mathlib.Tactic

/-! # Long rival edges isolated from the optimum

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
The definition uses only geometry and two returns. No prediction of the slope is required. Separate the large turns, which were handled by compulsory selection.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


def isolatedAlt (W : ℝ → ℝ) (D b ρ C H s : ℝ) (M : ℕ)
    (x : ℕ → ℝ) (j : ℕ) (y : ℕ → ℝ) (m : ℕ) :=
  (range m).filter fun i => i+2 ≤ m ∧
    b ≤ y (i+1)-y i ∧ y (i+1)-y i ≤ D/4 ∧
    D ≤ y (i+2)-y (i+1) ∧ y (i+2)-y (i+1) ≤ 4*D ∧
    (∀ k ≤ j, x k ∉ Set.Ioo (y (i+1)-b) (y (i+1)+ρ)) ∧
    ∃ a f c d, returnPair W H s x j y m a f c d ∧ c ≤ i ∧ i+2 ≤ d ∧
      d-c ≤ M ∧ x (f+1)-x a ≤ C*D

def gentleAlt (W : ℝ → ℝ) (D b ρ C H s : ℝ) (M : ℕ)
    (x : ℕ → ℝ) (j : ℕ) (y : ℕ → ℝ) (m : ℕ) :=
  (isolatedAlt W D b ρ C H s M x j y m).filter fun i =>
    |edgeTurn W (y i) (y (i+1)) (y (i+2))| ≤ D

variable {W : ℝ → ℝ} {D b ρ C H s T : ℝ} {M j m i : ℕ} {x y : ℕ → ℝ}

theorem isolatedAlt.missed (hb : 0 < b) (hr : 0 < ρ)
    (hi : i ∈ isolatedAlt W D b ρ C H s M x j y m) : i ∈ missedKnots y m x j := by
  obtain ⟨h,h₁,_,_,_,_,hgap,_⟩ := mem_filter.mp hi
  refine mem_filter.mpr ⟨h,h₁,?_⟩
  rintro ⟨k,hk,he⟩
  exact hgap k hk ⟨by linarith only [hb,he],by linarith only [hr,he]⟩

theorem isolatedAlt.cover (hb : 0 < b) (hr : 0 < ρ) (ht : T ≤ D) :
    isolatedAlt W D b ρ C H s M x j y m ⊆
      returnAlt W T b H s M x j y m ∪ gentleAlt W D b ρ C H s M x j y m := by
  intro i hi
  apply mem_union.mpr
  rcases le_total (|edgeTurn W (y i) (y (i+1)) (y (i+2))|) D with he|he
  · exact Or.inr (mem_filter.mpr ⟨hi,he⟩)
  obtain ⟨_,_,hl,hu,hl',_,_,a,f,c,d,hp,hc,hd,hm,_⟩ := mem_filter.mp hi
  exact Or.inl (mem_filter.mpr ⟨isolatedAlt.missed hb hr hi,
    ⟨hl,by linarith only [hl,hu,hl',hb],ht.trans he⟩,a,f,c,d,hp,hc,hd,hm⟩)

theorem isolatedAlt.bracket {S : Set ℝ} {r : ℝ} (hb : 0 < b) (hr : 0 < ρ)
    (hx : Route S 0 r x j) (hy : Route S 0 r y m)
    (hi : i ∈ isolatedAlt W D b ρ C H s M x j y m) :
    ∃ k < j, x k ≤ y (i+1)-b ∧ y (i+1)+ρ ≤ x (k+1) := by
  obtain ⟨k,hk,hl,hu⟩ := hx.missing_bracket hy (isolatedAlt.missed hb hr hi)
  obtain ⟨_,_,_,_,_,_,hgap,_⟩ := mem_filter.mp hi
  exact ⟨k,hk,le_of_not_gt fun h => hgap k hk.le ⟨h,by linarith only [hl,hr]⟩,
    le_of_not_gt fun h => hgap _ hk ⟨by linarith only [hu,hb],h⟩⟩

end OracleCount.GridCone
