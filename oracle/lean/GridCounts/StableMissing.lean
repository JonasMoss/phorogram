module
public import GridCounts.StableDetour
public import GridCounts.StablePrune
import Mathlib.Tactic

/-! # Counting knots missing from a subsequence

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
For nested paths every missing knot is strictly inside a coarse
bin, and the number missing is exactly the difference of the counts.
-/

open Real Set MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {S : Set ℝ} {l r : ℝ} {x y : ℕ → ℝ} {j m i : ℕ}

theorem Route.missing_bracket (hx : Route S l r x j) (hy : Route S l r y m)
    (hi : i ∈ missedKnots y m x j) : ∃ t < j, x t < y (i+1) ∧ y (i+1) < x (t+1) := by
  obtain ⟨_,hij,hn⟩ := Finset.mem_filter.mp hi
  have he : ∃ t : ℕ, y (i+1) < x t := by
    refine ⟨j,?_⟩
    rw [hx.right,← hy.right]
    exact hy.mono (by omega : i+1 ≤ m) (le_refl m) hij
  have hj : Nat.find he ≤ j := Nat.find_min' he (by
    rw [hx.right,← hy.right]
    exact hy.mono (by omega : i+1 ≤ m) (le_refl m) hij)
  have h := Nat.find_spec he
  generalize ht : Nat.find he = t at h hj
  cases t with
  | zero =>
    rw [hx.left,← hy.left] at h
    exact (h.not_ge (hy.mono.monotoneOn (Nat.zero_le _) (show i+1 ≤ m by omega) (Nat.zero_le _))).elim
  | succ t =>
    have nh := Nat.find_min he (show t < Nat.find he by omega)
    exact ⟨t,hj,lt_of_le_of_ne (le_of_not_gt nh) (fun heq => hn ⟨t,by omega,heq⟩),h⟩

theorem Route.count_missing (hx : Route S l r x j) (hy : Route S l r y m) :
    (m:ℝ)-j = ((missedKnots y m x j).card:ℝ) - (missedKnots x j y m).card := by
  have h (x y : ℕ → ℝ) (j m : ℕ) : ((nearKnots 1 x j y m).card:ℝ) +
      (farKnots 1 x j y m).card = (missedKnots x j y m).card := by
    exact_mod_cast Finset.card_filter_add_card_filter_not
      (s:=missedKnots x j y m) (nearEnds 1 x j y m)
  linarith only [route_count_detour hy hx 1,h x y j m,h y x m j]

theorem Route.count_nested (hx : Route S l r x j) (hy : Route S l r y m)
    (hsub : ∀ t ≤ j, x t ∈ y '' Iic m) :
    (m:ℝ)-j = ((missedKnots y m x j).card:ℝ) := by
  have hm : missedKnots x j y m = ∅ := by
    refine Finset.eq_empty_of_forall_notMem fun t ht => ?_
    obtain ⟨_,hi,he⟩ := Finset.mem_filter.mp ht
    exact he (hsub (t+1) (by omega))
  rw [hx.count_missing hy,hm,Finset.card_empty,Nat.cast_zero,sub_zero]

end OracleCount.GridCone
