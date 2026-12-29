module
public import GridCounts.StableVariationWidth
public import GridCounts.Tree
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Tactic

/-! # Time cells occupied by a route

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Truncated width controls the number of cells containing knots at each
dyadic scale. The cells at coarser scales are exactly the ancestors of
the occupied leaves.
-/

open Finset
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

/-- Include the cells of both endpoints. -/
def occupiedCells (D : ℝ) (x : ℕ → ℝ) (j : ℕ) :=
  (range (j+1)).image fun i => ⌊x i / D⌋₊

variable {S : Set ℝ} {L D : ℝ} {x : ℕ → ℝ} {j : ℕ}

/-- Charge the fractional part of the last knot in addition to the
cell count. For a short bin their combined increase is at most the
width in cell units. For a long bin each increases by at most one. -/
private theorem cell_step {a b : ℝ} {A : Finset ℕ} (hD : 0 < D)
    (ha : 0 ≤ a) (hab : a ≤ b) (hA : ⌊a/D⌋₊ ∈ A) :
    ((insert ⌊b/D⌋₊ A).card : ℝ) + b/D - ⌊b/D⌋₊ ≤
      (A.card : ℝ) + a/D - ⌊a/D⌋₊ + (2/D)*min D (b-a) := by
  have hinc : ((insert ⌊b/D⌋₊ A).card : ℝ) ≤ A.card + 1 := by
    exact_mod_cast card_insert_le _ _
  rcases le_total D (b-a) with h|h
  · rw [min_eq_left h,div_mul_cancel₀ _ hD.ne']
    linarith only [hinc,Nat.floor_le (div_nonneg ha hD.le),Nat.lt_floor_add_one (b/D)]
  rw [min_eq_right h,show (2/D)*(b-a) = 2*(b/D-a/D) by ring]
  have hdiv := div_le_div_of_nonneg_right hab hD.le
  rcases (Nat.floor_mono hdiv).eq_or_lt with he|hlt
  · rw [← he,insert_eq_of_mem hA]
    linarith only [hdiv]
  have hcast : (⌊a/D⌋₊ : ℝ)+1 ≤ ⌊b/D⌋₊ := by exact_mod_cast hlt
  linarith only [hinc,hcast,hdiv]

theorem Route.occupied_le (hx : Route S 0 L x j) (hD : 0 < D) :
    ((occupiedCells D x j).card : ℝ) ≤
      2 + (2/D)*∑ i ∈ range j, min D (x (i+1)-x i) := by
  have hpos (n : ℕ) (hn : n ≤ j) : 0 ≤ x n :=
    hx.left ▸ hx.mono.monotoneOn (Nat.zero_le j) hn (Nat.zero_le n)
  have h (n : ℕ) (hn : n ≤ j) :
      ((occupiedCells D x n).card : ℝ) + x n/D - ⌊x n/D⌋₊ ≤
        1 + (2/D)*∑ i ∈ range n, min D (x (i+1)-x i) := by
    induction n with
    | zero => simp [occupiedCells,hx.left]
    | succ n ih =>
      have he : occupiedCells D x (n+1) = insert ⌊x (n+1)/D⌋₊ (occupiedCells D x n) := by
        rw [occupiedCells,range_add_one,image_insert,occupiedCells]
      have hm : ⌊x n/D⌋₊ ∈ occupiedCells D x n :=
        mem_image.mpr ⟨n,mem_range.mpr (Nat.lt_succ_self _),rfl⟩
      rw [he,sum_range_succ,mul_add,← add_assoc]
      exact (cell_step hD (hpos n (by omega)) (hx.inc n hn).le hm).trans
        (add_le_add (ih (by omega)) le_rfl)
  linarith only [h j le_rfl,Nat.floor_le (div_nonneg (hpos j le_rfl) hD.le)]

theorem Route.occupied_level (_hx : Route S 0 L x j) (_hD : 0 < D) (v : ℕ) :
    (occupiedCells D x j).image (fun l => l/2^v) = occupiedCells (D*2^v) x j := by
  rw [occupiedCells,image_image,occupiedCells]
  apply image_congr
  intro i _
  simp only [Function.comp_apply,← Nat.floor_div_natCast,Nat.cast_pow,Nat.cast_ofNat,div_div]

theorem Route.occupied_root (hx : Route S 0 L x j) (hD : 0 < D) {n : ℕ}
    (hn : L < D*2^n) : ∀ a ∈ occupiedCells D x j, a/2^n = 0 := by
  intro a ha
  have hm := mem_image_of_mem (fun l : ℕ => l/2^n) ha
  rw [hx.occupied_level hD n] at hm
  obtain ⟨i,hi,he⟩ := mem_image.mp hm
  have hi' := Nat.lt_succ_iff.mp (mem_range.mp hi)
  have hxL := (hx.mono.monotoneOn hi' (le_refl j) hi').trans_eq hx.right
  rw [← he]
  exact Nat.floor_eq_zero.mpr ((div_lt_one (by positivity)).mpr (hxL.trans_lt hn))

end OracleCount.GridCone
