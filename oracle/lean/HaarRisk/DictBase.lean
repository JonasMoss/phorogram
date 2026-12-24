module
public import HaarRisk.Tree
public import AlmostSure.Bins
import Mathlib.Tactic

/-! Interval trees with a prescribed finite set of available cuts per interval.
Trees are finite, with no common depth bound. -/
noncomputable section
@[expose] public section
namespace OracleCount.HaarRisk
open AlmostSure

def Tree.bins (l r : ℝ) : Tree → Bins
  | .leaf => {(l,r)}
  | .split t L R => L.bins l t ∪ R.bins t r

def Tree.Allowed (D : ℝ → ℝ → Finset ℝ) (l r : ℝ) : Tree → Prop
  | .leaf => True
  | .split t L R => t ∈ D l r ∧ L.Allowed D l t ∧ R.Allowed D t r

variable {η l r t : ℝ} {T U L R : Tree} {D : ℝ → ℝ → Finset ℝ}

theorem Tree.Valid.bins_part (hv : T.Valid η l r) : PartOn l r (T.bins l r) := by
  induction T generalizing l r with
  | leaf => exact PartOn.single hv.lt
  | split t L R ih jh =>
    rw [Tree.Valid] at hv
    exact (ih hv.2.2.2.2.1).union (jh hv.2.2.2.2.2) hv.1.le hv.2.1.le

theorem Tree.Valid.bins_free (hv : T.Valid η 0 1) : FreePartition (T.bins 0 1) :=
  PartOn.free.mp hv.bins_part

theorem Tree.Valid.bins_disjoint (hv : (Tree.split t L R).Valid η l r) :
    Disjoint (L.bins l t) (R.bins t r) := by
  rw [Tree.Valid] at hv
  refine Finset.disjoint_left.mpr fun e he he' => ?_
  obtain ⟨_,h1,h2⟩ := hv.2.2.2.2.1.bins_part.proper e he
  exact h1.not_ge (h2.trans (hv.2.2.2.2.2.bins_part.proper e he').1)

theorem Tree.Valid.bins_card (hv : (Tree.split t L R).Valid η l r) :
    ((Tree.split t L R).bins l r).card = (L.bins l t).card + (R.bins t r).card :=
  Finset.card_union_of_disjoint hv.bins_disjoint

theorem Prunes.dict_valid (hp : Prunes U T) (hv : T.Valid η l r) : U.Valid η l r := by
  induction hp generalizing l r with
  | stop => exact hv.lt
  | keep t _ _ ih jh =>
    rw [Tree.Valid] at hv ⊢
    exact ⟨hv.1,hv.2.1,hv.2.2.1,hv.2.2.2.1,ih hv.2.2.2.2.1,jh hv.2.2.2.2.2⟩

theorem Prunes.allowed (hp : Prunes U T) (ha : T.Allowed D l r) : U.Allowed D l r := by
  induction hp generalizing l r with
  | stop => trivial
  | keep t _ _ ih jh =>
    rw [Tree.Allowed] at ha ⊢
    exact ⟨ha.1,ih ha.2.1,jh ha.2.2⟩

end OracleCount.HaarRisk
