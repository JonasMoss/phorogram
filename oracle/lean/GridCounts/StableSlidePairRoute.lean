module
public import GridCounts.StableSlideRoute
public import GridCounts.StableSlidePair
import Mathlib.Tactic

/-! # Replacing a run of disputed knots by its first and last knots

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Joining the two knots by a chord can only decrease the quadratic
energy. Allow the entire cubic cost of the chord in the upper bound.
For a single disputed knot both sums over the interior are empty.
-/

open Set
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {S T : Set ℝ} {l r γ : ℝ} {x u : ℕ → ℝ} {W : ℝ → ℝ} {j m i k : ℕ}

private theorem Route.chord_energy (hx : Route T l r x j) (hi : i ≤ k) (hk : k ≤ j)
    (W : ℝ → ℝ) :
    (W (x k) - W (x i))^2 / (x k - x i) ≤ pathCost (fee W id 0) x i k := by
  have hd (n : ℕ) (hn : n ∈ Finset.Ico i k) : x n < x (n+1) :=
    hx.inc n ((Finset.mem_Ico.mp hn).2.trans_le hk)
  have h := Finset.sq_sum_div_le_sum_sq_div (Finset.Ico i k)
    (fun n => W (x (n+1)) - W (x n)) (g := fun n => x (n+1)-x n)
    (fun n hn => sub_pos.mpr (hd n hn))
  rw [Finset.sum_Ico_sub (fun n => W (x n)) hi,Finset.sum_Ico_sub x hi] at h
  refine h.trans (Finset.sum_le_sum fun n hn => ?_)
  rw [fee_slide W (hd n hn),slideFee]
  have := sub_pos.mpr (hd n hn)
  exact le_add_of_nonneg_left (by positivity)

theorem turnNear.pair_upper (hf : (T ∩ Icc l r).Finite) (hsub : S ⊆ T)
    (hx : turnNear T l r γ W x j) (hi : i+1 ≤ k) (hk : k+1 ≤ j)
    (hxS : ∀ n ≤ j, n ≤ i ∨ k < n → x n ∈ S) (hy : Route S l r u m) :
    pairValue S l r W (x i) (x (k+1)) (x (i+1)) (x k) (W (x (i+1))) (W (x k)) ≤
      γ + (x k - x (i+1))^3/12 := by
  let F := fee W id 0
  have hs := hf.subset (inter_subset_inter_left _ hsub)
  have hleft := hx.1.slide_segment_part hs (Nat.zero_le i) (by omega)
    (fun n _ hn => hxS n (by omega) (.inl hn)) F
  have hright := hx.1.slide_segment_part hs hk le_rfl
    (fun n hn hn' => hxS n hn' (.inr hn)) F
  rw [hx.1.left] at hleft
  rw [hx.1.right] at hright
  have hm := slide_segment_subset hf hsub (hy.left ▸ hy.mem 0 (Nat.zero_le m))
    (hy.right ▸ hy.mem m le_rfl) ((hx.1.site hk).2.1.trans (hx.1.site hk).2.2) F
  have hc : pathCost F x 0 j ≤ segmentValue T l r F + γ := hx.2
  rw [← pathCost_add F x (Nat.zero_le (k+1)) hk,
    ← pathCost_add F x (Nat.zero_le k) (Nat.le_succ k),pathCost_single,
    ← pathCost_add F x (Nat.zero_le (i+1)) hi,
    ← pathCost_add F x (Nat.zero_le i) (Nat.le_succ i),pathCost_single] at hc
  simp only [pairValue,← fee_slide W (hx.1.inc i (by omega)),← fee_slide W (hx.1.inc k hk)]
  unfold slideFee
  linarith only [hleft,hright,hm,hc,hx.1.chord_energy hi (by omega) W]

end OracleCount.GridCone
