module
public import HaarRisk.CartSigned
import Mathlib.Tactic

/-! Joint extrema for the two CART tests. See cart-wedge.md for the
probability argument and wedge.py for the integer integration. -/

noncomputable section
@[expose] public section
namespace OracleCount.Cart.Wedge

/-- G minus the full possible overspend on a small negative switch. -/
theorem partial_credit {g A n b s cost : ℝ} (hcost : min b n ≤ cost)
    (hs : s ≤ b-g) (hb : b = 4*A^2/3) (hn : 3*A^2/4 ≤ n) :
    s + (g-7*A^2/12) ≤ cost := by
  apply le_trans _ hcost
  exact le_min (by linarith [sq_nonneg A]) (by linarith)

/-- The cap can be chosen for a whole length cell, including when
the guaranteed reserve at that cap is zero. -/
theorem compensate_switch {g c d : ℝ} (hd : d ≤ g) :
    min 0 (g-c) + max 0 (c-d) ≤ g-d := by
  rw [← max_add_add_left]
  exact max_le (by linarith [min_le_left (0:ℝ) (g-c)])
    (by linarith [min_le_right (0:ℝ) (g-c)])

/-- The envelope of A h + y/h is attained at an endpoint in h.
R is an upper bound for the raw ordinate y = h z. -/
theorem envelope {A h z c R : ℝ} (ha : 0 ≤ A)
    (hc : 0 < c) (hh : h ∈ Set.Icc c 1) (hy : h*z ≤ R) :
    A*h+z ≤ max (A+R) (c*A+R/c) := by
  rcases le_total z A with h₁|h₁
  · apply le_max_of_le_left
    nlinarith [mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr hh.2)]
  · apply le_max_of_le_right
    rw [← sub_le_iff_le_add', le_div_iff₀ hc]
    have hz : c*A ≤ z := (mul_le_of_le_one_left ha (hh.1.trans hh.2)).trans h₁
    nlinarith [mul_nonneg (sub_nonneg.mpr hh.1) (sub_nonneg.mpr hz)]

/-- On agreement, the negative raw peak S is controlled by the actual
winning height, even when S itself is negative. -/
theorem agreement {A m h z S : ℝ} (ha : 0 ≤ A) (hm : 0 ≤ m)
    (hh : h ∈ Set.Icc (0:ℝ) 1) (hy : S = -(h*z)) (hv : -m ≤ A*h+z) :
    S ≤ A+m := by
  have hz : -(A+m) ≤ z := by
    linarith [mul_le_of_le_one_left ha hh.2]
  linarith [mul_le_mul_of_nonneg_left hz hh.1,
    mul_le_of_le_one_left (add_nonneg ha hm) hh.2]

/-- The winner has noise greater than -r whenever its square is
strictly below r². Its ordinate is a witness for the maximum. -/
theorem witness {r h z R : ℝ} (hr : 0 ≤ r) (hh : h ∈ Set.Icc (0:ℝ) 1)
    (hz : z^2 < r^2) (hy : h*z ≤ R) : -r < R := by
  have h₀ : -r < z := by nlinarith
  rcases eq_or_lt_of_le hh.1 with h|h
  · rw [← h,zero_mul] at hy
    linarith [sq_nonneg z, show 0 < r by nlinarith]
  linarith [mul_lt_mul_of_pos_left h₀ h, mul_le_of_le_one_left hr hh.2]

/-- A tighter upper cap for small noise, uniform on a length cell. -/
theorem cap {A B h z r : ℝ} (hA : 0 ≤ A) (ha : A ≤ B) (hr : r ≤ B)
    (hh : h ∈ Set.Icc (0.866:ℝ) 1) (ht : A*h+z ≤ A+r) :
    h*z ≤ r+0.134*(B-r) := by
  have h₁ : A*h ≤ B := (mul_le_of_le_one_right hA hh.2).trans ha
  linarith [mul_le_mul_of_nonneg_left ht (show 0 ≤ h by linarith [hh.1]),
      mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 1-h by linarith [hh.2]),
      mul_le_mul_of_nonneg_right hh.1 (sub_nonneg.mpr hr)]

/-- On a small negative win all raw ordinates are negative and the
upper edge of their strip is at most -A/2. -/
theorem small_switch {A c h z t : ℝ} (ha : 0 ≤ A) (hc : 0.866 ≤ c)
    (hc' : c^2 = 3/4) (hh : h ∈ Set.Icc c 1)
    (ht : c*t = A/4) (ht' : 0 ≤ t) (hz : |A*h+z| ≤ t) :
    -(1.289*A) ≤ h*z ∧ h*z ≤ -A/2 := by
  have ht₁ : t ≤ 0.289*A := by nlinarith
  have hh₁ : 0 ≤ h := by linarith [hh.1]
  have h₂ := mul_le_of_le_one_right ha hh.2
  constructor
  · have h₃ : -(1.289*A) ≤ z := by linarith [(abs_le.mp hz).1]
    linarith [mul_le_mul_of_nonneg_left h₃ hh₁,
      mul_le_of_le_one_right ha hh.2]
  · have h₃ : t ≤ A*(h+c) := by nlinarith [hh.1]
    linarith [mul_le_mul_of_nonneg_left (abs_le.mp hz).2 hh₁,
      mul_le_mul_of_nonneg_left h₃ (sub_nonneg.mpr hh.1),
      congrArg (fun w : ℝ => A*w) hc']

end OracleCount.Cart.Wedge
