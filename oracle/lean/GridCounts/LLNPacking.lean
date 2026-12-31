module
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

/-! # Nearby windows in a separated family

For oracle/notes/ratio-one-general.md, §5, Step 4.
Counting the window itself costs one extra spacing in the bound.
-/

open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {ι : Type*} [Fintype ι] {x : ι → ℝ} {ζ d c : ℝ}

/-- Half-open cells of width `d` hold at most one centre each. -/
theorem lln_near_card (hζ : 0 < ζ) (hd : 0 < d)
    (hsep : ∀ i j, i ≠ j → d ≤ |x i - x j|) (i : ι) :
    ((Finset.univ.filter fun j => |x i - x j| < ζ).card : ℝ) * d ≤ 2 * ζ + d := by
  let s := Finset.univ.filter fun j => |x i - x j| < ζ
  let cell := fun j => ⌊(x j - x i + ζ) / d⌋₊
  have bounds (j) (hj : j ∈ s) :
      (cell j : ℝ) * d ≤ x j - x i + ζ ∧
      x j - x i + ζ < ((cell j : ℝ) + 1) * d := by
    have h := abs_lt.mp (Finset.mem_filter.mp hj).2
    exact ⟨(le_div_iff₀ hd).mp (Nat.floor_le (div_nonneg (by linarith) hd.le)),
      (div_lt_iff₀ hd).mp (Nat.lt_floor_add_one _)⟩
  have hcard : s.card ≤ (Finset.range (⌊2 * ζ / d⌋₊ + 1)).card := by
    refine Finset.card_le_card_of_injOn cell ?_ ?_
    · intro j hj
      have h := abs_lt.mp (Finset.mem_filter.mp hj).2
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le
        (Nat.floor_mono (div_le_div_of_nonneg_right (by linarith) hd.le)))
    · intro j hj k hk heq
      have h := bounds j hj
      rw [heq] at h
      have h' := bounds k hk
      by_contra hne
      exact (not_lt_of_ge (hsep j k hne)) (abs_lt.mpr ⟨by linarith, by linarith⟩)
  rw [Finset.card_range] at hcard
  have hcast : (s.card : ℝ) ≤ (⌊2 * ζ / d⌋₊ : ℝ) + 1 := by exact_mod_cast hcard
  refine (mul_le_mul_of_nonneg_right hcast hd.le).trans ?_
  rw [add_mul, one_mul]
  exact add_le_add_left ((le_div_iff₀ hd).mp (Nat.floor_le (by positivity))) _

/-- A lower bound on total length gives a common bound for each row
of the pair count, also when the windows lie in several intervals. -/
theorem lln_near_share (hζ : 0 < ζ) (hd : 0 < d) (hc : 0 < c)
    (hlen : c ≤ Fintype.card ι * d) (hsep : ∀ i j, i ≠ j → d ≤ |x i - x j|)
    (i : ι) :
    ((Finset.univ.filter fun j => |x i - x j| < ζ).card : ℝ) ≤
      Fintype.card ι * ((2 * ζ + d) / c) := by
  rw [← mul_div_assoc, le_div_iff₀ hc]
  refine (mul_le_mul_of_nonneg_left hlen (Nat.cast_nonneg _)).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (lln_near_card hζ hd hsep i) (Nat.cast_nonneg _)

end OracleCount.GridCone
