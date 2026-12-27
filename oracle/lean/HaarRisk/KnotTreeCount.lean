module

public import HaarRisk.KnotTree
public import HaarRisk.KnotFreeBase
import Mathlib.Tactic

/-! # Counting prunings subject to a minimum width

See oracle/notes/knot-stein.md, "Why preassigned trees miss the free
optimum", equation (10). The common refinement of all feasible
prunings still respects the minimum width, so its labels give a single
finite set whose subsets encode all those prunings. -/

noncomputable section
@[expose] public section
namespace OracleCount.Knot
open Finset Real

namespace SplitTree
variable {ι : Type} [DecidableEq ι] {T : SplitTree ι} {δ : ℝ}

theorem floor_count {S : Finset ι} (h : T.AllowsFloor δ S) (hd : 0 < δ) :
    (S.card + 1 : ℝ)*δ ≤ T.width := by
  induction h with
  | stop hw => simpa using hw
  | @split i l r A B _ _ ih jh =>
    have hcard : (↑(insert i (A ∪ B)).card : ℝ) ≤ A.card + (B.card : ℝ) + 1 := by
      exact_mod_cast (card_insert_le i (A ∪ B)).trans
        (Nat.add_le_add_right (card_union_le A B) 1)
    rw [width]
    linarith only [ih, jh, mul_le_mul_of_nonneg_right hcard hd.le]

theorem pruning_count (s : Finset (Finset ι))
    (h : ∀ S ∈ s, T.AllowsFloor δ S) (hd : 0 < δ) :
    (s.card : ℝ) ≤ exp ((Real.log 2/δ)*T.width) := by
  by_cases hn : s.Nonempty
  · let U := s.biUnion id
    have hu : T.AllowsFloor δ U := allowsFloor_biUnion hn h
    have hc : (U.card : ℝ) ≤ T.width / δ :=
      (le_div_iff₀ hd).mpr (by linarith [floor_count hu hd])
    have hs : s ⊆ U.powerset := fun S hS =>
      mem_powerset.mpr fun i hi => mem_biUnion.mpr ⟨S, hS, hi⟩
    calc
      (s.card : ℝ) ≤ U.powerset.card := by exact_mod_cast card_le_card hs
      _ = exp (U.card * Real.log 2) := by
        rw [card_powerset, exp_natCast_mul, exp_log (by norm_num : (0:ℝ)<2)]
        push_cast
        rfl
      _ ≤ exp ((Real.log 2/δ)*T.width) := by
        apply exp_le_exp.mpr
        convert mul_le_mul_of_nonneg_right hc (Real.log_nonneg (by norm_num : (1:ℝ)≤2)) using 1
        ring
  · simp only [Finset.not_nonempty_iff_eq_empty.mp hn, card_empty, Nat.cast_zero]
    exact (exp_pos _).le

end SplitTree

namespace Free

/-- A tree gives at most one decoded partition for each feasible pruning.
The count allows any deterministic decoder, so it applies also to lists
obtained by deleting or identifying some of these partitions. -/
def FromTree (δ L : ℝ) (A : Finset Bins) : Prop :=
  ∃ (ι : Type) (_ : DecidableEq ι) (T : SplitTree ι) (s : Finset (Finset ι))
    (decode : Finset ι → Bins),
    T.width = L ∧ (∀ S ∈ s, T.AllowsFloor δ S) ∧ A ⊆ s.image decode

variable {δ L C : ℝ}

theorem FromTree.card_le {A : Finset Bins} (h : FromTree δ L A) (hd : 0 < δ) :
    (A.card : ℝ) ≤ exp ((Real.log 2/δ)*L) := by
  obtain ⟨ι, inst, T, s, decode, rfl, hf, hs⟩ := h
  exact le_trans (by exact_mod_cast (card_le_card hs).trans card_image_le)
    (SplitTree.pruning_count s hf hd)

/-- Replacing an exponential list of trees by its decoded prunings costs
at most log(2)/δ in the exponential rate per unit length. -/
theorem tree_count {J : Type} (trees : Finset J) (A : J → Finset Bins)
    (hc : (trees.card : ℝ) ≤ exp (C*L)) (hd : 0 < δ)
    (h : ∀ j ∈ trees, FromTree δ L (A j)) :
    ((trees.biUnion A).card : ℝ) ≤ exp ((C+Real.log 2/δ)*L) := by
  calc
    ((trees.biUnion A).card : ℝ) ≤ ∑ j ∈ trees, ((A j).card : ℝ) := by
      exact_mod_cast (card_biUnion_le (s := trees) (t := A))
    _ ≤ ∑ _j ∈ trees, exp ((Real.log 2/δ)*L) :=
      sum_le_sum fun j hj => (h j hj).card_le hd
    _ = trees.card * exp ((Real.log 2/δ)*L) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ exp ((C+Real.log 2/δ)*L) := by
      rw [add_mul, exp_add]
      exact mul_le_mul_of_nonneg_right hc (exp_pos _).le

end Free
end OracleCount.Knot
