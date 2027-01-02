module
public import GridCounts.StableVariation
import Mathlib.Tactic

/-! # Slope comparison on disjoint stretches

For oracle/notes/ratio-one-general.md §8, the zero-price stability
criterion. On each stretch of a route, the slope of its endpoint secant
is a weighted mean of all edge slopes. Its distance to any one of
them is bounded by the sum of all absolute changes on the stretch.
-/

noncomputable section
@[expose] public section
namespace OracleCount.GridCone

open Finset
open scoped Classical

variable {S : Set ℝ} {W : ℝ → ℝ} {x y : ℕ → ℝ} {a b i j m : ℕ} {l r : ℝ}

private theorem variation_slope (W : ℝ → ℝ) (x : ℕ → ℝ) {k : ℕ}
    (hi : i ∈ Ico a b) (hk : k ∈ Ico a b) :
    |edgeSlope W (x i) (x (i+1)) - edgeSlope W (x k) (x (k+1))| ≤
      ∑ n ∈ Ico a (b-1), |edgeTurn W (x n) (x (n+1)) (x (n+2))| := by
  let f (n : ℕ) := edgeSlope W (x n) (x (n+1))
  have h (s t : ℕ) (hs : s ∈ Ico a b) (ht : t ∈ Ico a b) (hst : s ≤ t) :
      |f t - f s| ≤ ∑ n ∈ Ico a (b-1), |f (n+1)-f n| := by
    rw [← sum_Ico_sub f hst]
    refine (abs_sum_le_sum_abs ..).trans (sum_le_sum_of_subset_of_nonneg ?_
      (fun _ _ _ => abs_nonneg _))
    intro n hn
    simp only [mem_Ico] at hs ht hn ⊢
    omega
  rcases le_total k i with hki|hik
  · exact h k i hk hi hki
  · rw [abs_sub_comm]
    exact h i k hi hk hik

theorem Route.edgeSlope_secant (hx : Route S l r x j) (hb : b ≤ j)
    (hi : i ∈ Ico a b) (W : ℝ → ℝ) :
    |edgeSlope W (x i) (x (i+1)) - edgeSlope W (x a) (x b)| ≤
      ∑ n ∈ Ico a (b-1), |edgeTurn W (x n) (x (n+1)) (x (n+2))| := by
  let D := ∑ n ∈ Ico a (b-1), |edgeTurn W (x n) (x (n+1)) (x (n+2))|
  let f := edgeSlope W (x i) (x (i+1))
  have hab : a < b := (mem_Ico.mp hi).1.trans_lt (mem_Ico.mp hi).2
  have hp := sub_pos.mpr (hx.mono (hab.le.trans hb) hb hab)
  have h (k : ℕ) (hk : k ∈ Ico a b) :
      |f*(x (k+1)-x k)-(W (x (k+1))-W (x k))| ≤ D*(x (k+1)-x k) := by
    have h₀ := sub_pos.mpr (hx.inc k ((mem_Ico.mp hk).2.trans_le hb))
    have he : edgeSlope W (x k) (x (k+1)) * (x (k+1)-x k) = W (x (k+1))-W (x k) :=
      div_mul_cancel₀ _ h₀.ne'
    rw [← he,← sub_mul,abs_mul,abs_of_pos h₀]
    exact mul_le_mul_of_nonneg_right (variation_slope W x hi hk) h₀.le
  have hs := (abs_sum_le_sum_abs ..).trans (sum_le_sum h)
  rw [sum_sub_distrib,← mul_sum,← mul_sum,sum_Ico_sub x hab.le,
    sum_Ico_sub (fun k => W (x k)) hab.le] at hs
  apply le_of_mul_le_mul_right _ hp
  rw [← abs_of_pos hp,← abs_mul,sub_mul,abs_of_pos hp]
  refine le_trans (le_of_eq ?_) hs
  unfold f edgeSlope
  rw [div_mul_cancel₀ _ hp.ne']

/-- Each stretch can choose any one of its edges. Only the interior
turns need to be missed, and each can be counted at most once. -/
theorem Route.missedTurn_secants (hx : Route S l r x j) {ι : Type*} (D : Finset ι)
    (a b i : ι → ℕ) (hb : ∀ t ∈ D, b t ≤ j) (hi : ∀ t ∈ D, i t ∈ Ico (a t) (b t))
    (hm : ∀ t ∈ D, ∀ n ∈ Ico (a t) (b t - 1), ¬ UsesSite y m (x (n+1)))
    (hd : (D : Set ι).PairwiseDisjoint fun t => Ico (a t) (b t - 1)) (W : ℝ → ℝ) :
    (∑ t ∈ D, |edgeSlope W (x (i t)) (x (i t+1)) - edgeSlope W (x (a t)) (x (b t))|) ≤
      missedTurn W x j y m := by
  refine (sum_le_sum fun t ht => hx.edgeSlope_secant (hb t ht) (hi t ht) W).trans ?_
  rw [← sum_biUnion hd]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => abs_nonneg _)
  intro n hn
  obtain ⟨t,ht,hnt⟩ := mem_biUnion.mp hn
  have := (mem_Ico.mp hnt).2
  have := hb t ht
  exact mem_filter.mpr ⟨mem_range.mpr (by omega),by omega,hm t ht n hnt⟩

end OracleCount.GridCone
