import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Cubic gap sums and squared distance to the nearest knot

On each gap the nearest-knot distance is a tent. Its squared integral
is one twelfth of the cubed gap length, including gaps of length zero.
-/

open Set MeasureTheory
namespace GreedyNominal

/-- The two halves of the tent contribute equally. -/
theorem cubic_gap {d : ℝ → ℝ} {a b r : ℝ} (hd : Continuous d) (hab : a ≤ b)
    (ht : ∀ x ∈ Icc a b, d x = r * min (x - a) (b - x)) :
    r^2 * (b - a)^3 = 12 * ∫ x in a..b, d x ^ 2 := by
  let m := (a + b) / 2
  have ham : a ≤ m := by unfold m; linarith
  have hmb : m ≤ b := by unfold m; linarith
  have hL : (∫ x in a..m, d x ^ 2) = r^2 * (b - a)^3 / 24 := by
    calc
      _ = ∫ x in a..m, r^2 * (x - a)^2 := by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [uIcc_of_le ham] at hx
        have hx' : x - a ≤ b - x := by
          have : x ≤ (a + b) / 2 := hx.2
          linarith
        beta_reduce
        rw [ht x ⟨hx.1, hx.2.trans hmb⟩, min_eq_left hx', mul_pow]
      _ = _ := by
        rw [intervalIntegral.integral_const_mul,
          intervalIntegral.integral_comp_sub_right (fun x => x^2), integral_pow]
        unfold m
        push_cast
        ring
  have hR : (∫ x in m..b, d x ^ 2) = r^2 * (b - a)^3 / 24 := by
    calc
      _ = ∫ x in m..b, r^2 * (b - x)^2 := by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [uIcc_of_le hmb] at hx
        have hx' : b - x ≤ x - a := by
          have : (a + b) / 2 ≤ x := hx.1
          linarith
        beta_reduce
        rw [ht x ⟨ham.trans hx.1, hx.2⟩, min_eq_right hx', mul_pow]
      _ = _ := by
        rw [intervalIntegral.integral_const_mul,
          intervalIntegral.integral_comp_sub_left (fun x => x^2), integral_pow]
        unfold m
        push_cast
        ring
  have hd2 : Continuous (fun x => d x ^ 2) := hd.pow 2
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hd2.intervalIntegrable a m) (hd2.intervalIntegrable m b), hL, hR]
  ring

/-- Exact identity for any ordered knot sequence from zero to one. Here
`d` is the distance to the nearest knot multiplied by `B`. -/
theorem cubic_gaps {d : ℝ → ℝ} {B k : ℕ} {z : ℕ → ℝ}
    (hd : Continuous d) (h0 : z 0 = 0) (hk : z k = 1)
    (hz : ∀ i < k, z i ≤ z (i+1))
    (ht : ∀ i < k, ∀ x ∈ Icc (z i) (z (i+1)),
      d x = (B:ℝ) * min (x - z i) (z (i+1) - x)) :
    (B:ℝ)^2 * (∑ i ∈ Finset.range k, (z (i+1) - z i)^3) =
      12 * ∫ x in (0:ℝ)..1, d x^2 := by
  have hd2 : Continuous (fun x => d x ^ 2) := hd.pow 2
  have hs := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
    (a := z) (n := k) (f := fun x => d x ^ 2) fun _ _ => hd2.intervalIntegrable _ _
  rw [h0, hk] at hs
  rw [← hs, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  exact cubic_gap hd (hz i (Finset.mem_range.mp hi)) (ht i (Finset.mem_range.mp hi))

end GreedyNominal
