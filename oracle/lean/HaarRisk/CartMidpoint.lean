module
public import HaarRisk.CartWedge
import Mathlib.Tactic

/-! Midpoint bounds for a signed CART search. The conditioning and
Brownian time inversion are paper arguments in cart-midpoint.md. -/

noncomputable section
@[expose] public section
namespace OracleCount.Cart.Midpoint

/-- A winner with small squared noise forces a crossing of a linear
boundary by the centered residual, regardless of the midpoint value. -/
theorem far_witness {A h y d u H Hd z z₀ r : ℝ}
    (ha : 0 ≤ A) (hdy : d ≤ y) (hy : y ≤ 1/2)
    (hh : h^2 = 1-y^2) (hu : 0 ≤ u) (ht : u*(1-y) = 2*y)
    (ht' : H^2 = 1+u) (hH : 1 ≤ Hd) (hHd : Hd ≤ H)
    (hr : 0 ≤ r) (hz : z^2 ≤ r^2) (hwin : A+z₀ ≤ A*h+z) :
    (A*d*(1-d)/4 - r/(Hd+1))*u ≤ H*z-z₀ := by
  have hz' : -r ≤ z := by nlinarith
  have hh' : y^2/2 ≤ 1-h := by nlinarith [sq_nonneg (1-h)]
  have h₁ : d*(1-d) ≤ y*(1-y) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hdy) (show 0 ≤ 1-d-y by linarith)]
  have h₂ : d*(1-d)*u/4 ≤ 1-h := by
    linarith [mul_le_mul_of_nonneg_right h₁ hu,congrArg (fun x : ℝ => x*y) ht]
  have h₃ : H-1 ≤ u/(Hd+1) := by
    rw [le_div_iff₀ (by linarith : 0 < Hd+1)]
    nlinarith [mul_le_mul_of_nonneg_left hHd (show 0 ≤ H-1 by linarith)]
  have h₄ := mul_le_mul_of_nonneg_left h₃ hr
  rw [← mul_div_assoc] at h₄
  rw [sub_mul,div_mul_eq_mul_div r (Hd+1)]
  linarith [mul_le_mul_of_nonneg_left h₂ ha,
    mul_le_mul_of_nonneg_left hz' (show 0 ≤ H-1 by linarith)]

/-- Midpoint cap, central low event and the exceptional distant winner.
The association hypothesis is inside the cap. -/
theorem layer {u f c v a miss tail : ℝ} (hf : 0 < f) (hu : 0 < u)
    (hc : c ≤ f) (hv : v ≤ u) (hassoc : a*f ≤ (f-c)*v)
    (hmiss : miss ≤ a/u+tail) :
    c/f-tail ≤ 1-miss := by
  have hb := Signed.clip hf hu (sub_nonneg.mpr hc) hv hassoc
  rw [sub_div, div_self hf.ne'] at hb
  linarith

/-- A child bonus fits alongside a truncated noise payment if either
the children meet the stated floor or the untruncated payment is large. -/
theorem reserve {k q r b floor kids : ℝ}
    (hb : b ≤ kids) (h : floor ≤ kids ∨ r ≤ q) :
    min floor (b+(r-k)) + min q k ≤ kids+q := by
  rcases h with h|h
  · exact add_le_add ((min_le_left _ _).trans h) (min_le_left _ _)
  · linarith [min_le_right floor (b+(r-k)), min_le_right q k]

/-- One large-node payment absorbs the extra copy of the offset
when the linear bound passes from the two children to the parent. -/
theorem offset {c a b d q l r : ℝ}
    (hl : c*a-d ≤ l) (hr : c*b-d ≤ r) (hq : d ≤ q) :
    c*(a+b)-d ≤ l+r+q := by linarith

theorem long_root {R L cost : ℝ} (hr : 96 ≤ R) (hl : L ≤ 3.64)
    (hp : 0.7919*R - L*0.181 ≤ L*cost) : 0.785*R ≤ L*cost := by
  linarith

/-- The original risk includes one unit of common noise in expectation.
For smaller roots we use just the nonnegative cost or the earlier table. -/
theorem restore_noise {R L cost : ℝ} (hl : 3.63 ≤ L) (hc : 0 ≤ cost)
    (hs : 1.75 ≤ R → 0.7508*R ≤ L*cost)
    (hb : 24 ≤ R → 0.7919*R-L*0.181 ≤ L*cost) :
    0.7919*R < L*(cost+1) := by
  rcases le_total 24 R with h|h
  · linarith [hb h]
  rcases le_total 1.75 R with k|k
  · linarith [hs k]
  · linarith [mul_nonneg (show 0 ≤ L by linarith) hc]

/-- Adding the same shift to all contrasts keeps all pairwise
comparisons, including the ties resolved by the leftmost rule. -/
theorem shift {ι : Type*} (score : ι → ℝ) (i j : ι) (x : ℝ) :
    (score i + x ≤ score j + x ↔ score i ≤ score j) ∧
    (score i + x < score j + x ↔ score i < score j) := by
  simp

/-- On the full middle window the connector energy is small enough
for either choice of the guard at the left endpoint. -/
theorem energy {g logThree : ℝ} (hg : g ≤ 1) (ht : logThree ≤ 1.1) :
    let e := (logThree-1)/2 + 99/(4*(33-4*g)) + 99/(4*(33-4*3))
    0.45*e ≤ 1 ∧ (g = 0 → 0.5*e ≤ 1) := by
  have h : 99/(4*(33-4*g)) ≤ 99/(4*29) := by
    apply div_le_div_of_nonneg_left <;> linarith
  dsimp
  constructor
  · linarith
  · intro h₀
    subst g
    linarith

/-- The truncated Gaussian second moment at radius 3, using a lower
Mills inequality, followed by the loss for the rest of the wall. -/
theorem guarded {v phi tail loss cost : ℝ} (hv : 0 ≤ v)
    (hp : phi ≤ 0.0045) (ht : 3*phi/10 ≤ tail) (hl : loss ≤ 0.0034)
    (hc : v*(1-6*phi+16*tail)-9*v*loss ≤ cost) : 0.964*v ≤ cost := by
  have h : 0.964 ≤ 1-6*phi+16*tail-9*loss := by linarith
  linarith [mul_le_mul_of_nonneg_left h hv]

end OracleCount.Cart.Midpoint
