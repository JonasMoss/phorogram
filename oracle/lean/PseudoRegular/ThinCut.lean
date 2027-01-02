module

public import PseudoRegular.ThinCutLower
public import PseudoRegular.ThinCutUpper
import Mathlib.Tactic

open Set
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

variable {A D Z : Set ℝ} {B X Y : Bins} {a b s : ℝ} {r : Bool}

/-- At zero price the cross gap contributes exactly its own cubic cost. -/
theorem thinRaw_zero_cut (r : Bool) (hA : IsCompact A) (hD : IsCompact D)
    (ha : IsGreatest A a) (hb : IsLeast D b) (hab : a ≤ b) :
    thinRaw r 0 (A ∪ D) = thinRaw r 0 A + thinRaw r 0 D + (b-a)^3/12 := by
  apply le_antisymm
  · simpa using thinRaw_cut_upper r (le_refl 0) hA hD ha hb hab
  simpa using thinRaw_cut_lower r (le_refl 0) hA hD ha hb hab

/-- Joining compact, ordered sets incurs at most one additional penalty.
Splitting at the two adjacent extremes costs at most seven. -/
theorem thinCost_cut (r : Bool) (hs : 0 ≤ s) (hA : IsCompact A) (hD : IsCompact D)
    (hnA : A.Nonempty) (hnD : D.Nonempty) (hsep : ∀ x ∈ A, ∀ y ∈ D, x ≤ y) :
    thinCost r s A + thinCost r s D - 7*s ≤ thinCost r s (A ∪ D) ∧
    thinCost r s (A ∪ D) ≤ thinCost r s A + thinCost r s D + s := by
  have ha : IsGreatest A (sSup A) := ⟨hA.sSup_mem hnA,fun _ hx => le_csSup hA.bddAbove hx⟩
  have hb : IsLeast D (sInf D) := ⟨hD.sInf_mem hnD,fun _ hx => csInf_le hD.bddBelow hx⟩
  have hab := hsep _ ha.1 _ hb.1
  unfold thinCost
  rw [thinRaw_zero_cut false hA hD ha hb hab]
  constructor
  · linarith only [thinRaw_cut_lower r hs hA hD ha hb hab]
  linarith only [thinRaw_cut_upper r hs hA hD ha hb hab]

theorem thinRaw_subsingleton (r : Bool) (hs : 0 ≤ s) (hZ : Z.Subsingleton) :
    thinRaw r s Z = 0 := by
  refine le_antisymm ?_ (thinRaw_nonneg hs hZ.isCompact)
  simpa [thinCubes,thinCount] using thinRaw_le (r := r) hs (ThinCover.empty hZ)

theorem thinCost_subsingleton (r : Bool) (hs : 0 ≤ s) (hZ : Z.Subsingleton) :
    thinCost r s Z = 0 := by
  rw [thinCost, thinRaw_subsingleton r hs hZ, thinRaw_subsingleton false le_rfl hZ, sub_zero]

theorem thinCost_cut' (r : Bool) (hs : 0 ≤ s) (hA : IsCompact A) (hD : IsCompact D)
    (hsep : ∀ x ∈ A, ∀ y ∈ D, x ≤ y) :
    thinCost r s A + thinCost r s D - 7*s ≤ thinCost r s (A ∪ D) ∧
    thinCost r s (A ∪ D) ≤ thinCost r s A + thinCost r s D + s := by
  rcases A.eq_empty_or_nonempty with rfl|hnA
  · rw [empty_union, thinCost_subsingleton r hs subsingleton_empty]
    constructor <;> linarith
  rcases D.eq_empty_or_nonempty with rfl|hnD
  · rw [union_empty, thinCost_subsingleton r hs subsingleton_empty]
    constructor <;> linarith
  exact thinCost_cut r hs hA hD hnA hnD hsep

end OracleCount.PseudoRegular
