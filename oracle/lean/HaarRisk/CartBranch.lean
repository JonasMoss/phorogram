module
public import HaarRisk.CartLocal
import Mathlib.Tactic

/-! Deterministic enclosures for one branch of a selected CART tree.
The adaptive Brownian band and sampling laws are on paper in cart-branch.md. -/

noncomputable section
@[expose] public section
namespace OracleCount.Cart.Branch

/-- Clear the geometric denominator using the *observed* height at z.
Here u = l², x,z are centered, t is the whole increment divided by l,
and w is the increment between z and x. -/
theorem witness {u x z v r t w B S H : ℝ}
    (hu : 0 < u) (hv : 0 < v) (hr : 0 < r)
    (hx : u*v^2 = u-4*x^2) (hz : u*r^2 = u-4*z^2)
    (hs : v*S = u*v^2/8 + B + w - (x-z)*t)
    (hh : r*H = u*r^2/8 + B) :
    v*(S-H) = w + (x-z)*((x+z)*((4*H/u)/(v+r)-1/2)-t) := by
  have he : (4*H/u)/(v+r)*((x-z)*(x+z)) = (r-v)*H := by
    field_simp
    linear_combination H*hx - H*hz
  linear_combination hs - hh - he + hx/8 - hz/8

/-- An affine comparison on a cell plus one residual band. The same
coefficient F is used at both endpoints, though it may depend on x. -/
theorem chord {a b x A B X z Z F p c lo hi : ℝ}
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hx : x = (1-p)*a + p*b)
    (hw : |X - ((1-p)*A+p*B)| ≤ c)
    (ha : lo ≤ A-Z+(a-z)*F ∧ A-Z+(a-z)*F ≤ hi)
    (hb : lo ≤ B-Z+(b-z)*F ∧ B-Z+(b-z)*F ≤ hi) :
    lo-c ≤ X-Z+(x-z)*F ∧ X-Z+(x-z)*F ≤ hi+c := by
  rw [hx]
  have hq := sub_nonneg.mpr hp'
  constructor
  · linarith [(abs_le.mp hw).1, mul_le_mul_of_nonneg_left ha.1 hq,
      mul_le_mul_of_nonneg_left hb.1 hp]
  · linarith [(abs_le.mp hw).2, mul_le_mul_of_nonneg_left ha.2 hq,
      mul_le_mul_of_nonneg_left hb.2 hp]

/-- A possible absolute-score winner survives at least one sign test. -/
theorem possible {S H Hlo Hhi v v₀ lo hi : ℝ}
    (hv : 0 ≤ v₀) (hv' : v₀ ≤ v)
    (hh : Hlo ≤ H) (hh' : H ≤ Hhi)
    (hd : lo ≤ v*(S-H)) (hd' : v*(S-H) ≤ hi)
    (hwin : |H| ≤ |S|) :
    2*v₀*max 0 (-Hhi) ≤ hi ∨ 2*v₀*max 0 Hlo ≤ -lo := by
  rcases le_total 0 S with hs | hs
  · left
    rw [abs_of_nonneg hs] at hwin
    have h : 2*max 0 (-Hhi) ≤ S-H := by
      rw [mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2)]
      exact max_le (by linarith [le_abs_self H]) (by linarith [neg_le_abs H])
    linarith [mul_le_mul hv' h (by positivity) (hv.trans hv')]
  · right
    rw [abs_of_nonpos hs] at hwin
    have h : 2*max 0 Hlo ≤ H-S := by
      rw [mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2)]
      exact max_le (by linarith [neg_le_abs H]) (by linarith [le_abs_self H])
    linarith [mul_le_mul hv' h (by positivity) (hv.trans hv')]

open Depth
variable {α : Type*} (G : Growth α)

def gain (i : α) := G.bias i - G.bias (G.left i) - G.bias (G.right i)
def saving (i : α) := max 0 (gain G i - G.noise i ^ 2)

theorem gain_eq (a b : ℝ) :
    (a+b)^3/12 - a^3/12 - b^3/12 = (a+b)*a*b/4 := by ring

theorem stump (i : α) : upper G 1 i = G.bias i - saving G i := by
  simp only [upper, saving, gain]
  rcases le_total (G.bias i)
    (G.noise i ^ 2 + G.bias (G.left i) + G.bias (G.right i)) with h|h
  · rw [min_eq_left h, max_eq_left (by linarith)]
    ring
  · rw [min_eq_right h, max_eq_right (by linarith)]
    ring

theorem charge_one (i : α) :
    charge G 1 i = min (G.noise i ^ 2)
      (gain G i + saving G (G.left i) + saving G (G.right i)) := by
  rw [charge, stump, stump, gain]
  congr 1
  ring

theorem reserve {i : α} {a n : ℝ} (ha : a ≤ gain G i) (hn : G.noise i ^ 2 ≤ n) :
    max 0 (a-n) ≤ saving G i := max_le_max le_rfl (sub_le_sub ha hn)

/-- Dropping either unobserved child saving to zero is safe. -/
theorem enclosed {i : α} {a n l r : ℝ} (ha : a ≤ gain G i)
    (hn : n ≤ G.noise i ^ 2) (hl : l ≤ saving G (G.left i))
    (hr : r ≤ saving G (G.right i)) :
    min n (a+l+r) ≤ charge G 1 i := by
  rw [charge_one]
  exact min_le_min hn (add_le_add (add_le_add ha hl) hr)

end OracleCount.Cart.Branch
