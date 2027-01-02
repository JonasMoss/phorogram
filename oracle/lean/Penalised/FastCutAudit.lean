module
public import Penalised.FastScore
import Mathlib.Tactic

/-! Deterministic comparisons used in the order-one critical window argument.
The Brownian probability and empirical approximation steps are external. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast

/-- Comparing two fits within one score unit at two different prices. -/
theorem penalty_at_higher_price {n : ℕ} {X : Fin n → ℝ} {D E : Bins}
    {α w x y : ℝ} (hxy : x < y)
    (hx : NearMax w 1 (criterion α x X) D)
    (hy : NearMax w 1 (criterion α y X) E) :
    penalty α X E ≤ penalty α X D + 2 / (y-x) := by
  have h₁ := hx.bound E hy.valid
  have h₂ := hy.bound D hx.valid
  unfold criterion at h₁ h₂
  rw [← sub_le_iff_le_add', le_div_iff₀ (sub_pos.mpr hxy)]
  linarith only [h₁,h₂]

namespace CutAudit

/-- One interval of a quadratic drift plus a path with increment z.
Here b is the coefficient a times the square root of L. -/
def cellScore (b x y z : ℝ) := (b*(y^2-x^2)/2+z)^2/(y-x)

private theorem expand_cell {x y : ℝ} (b z : ℝ) (h : x < y) :
    cellScore b x y z =
      b^2*((y^3-x^3)/3-(y-x)^3/12)+b*(x+y)*z+z^2/(y-x) := by
  have := sub_pos.mpr h
  unfold cellScore
  field_simp
  ring

/-- The two neighbouring long bins after an interior cut moves from t to t+v.
The original path increments are u and w. The increment from t to t+v is z. -/
theorem move_cut {x t y v : ℝ} (b u w z : ℝ)
    (hl : x < t) (hr : t < y) (hl' : x < t+v) (hr' : t+v < y) :
    cellScore b x (t+v) (u+z) + cellScore b (t+v) y (w-z) -
      (cellScore b x t u + cellScore b t y w) =
    b^2/4*(y-x)*(((y-t)-(t-x))*v-v^2) - b*(y-x)*z + b*v*(u+w) +
      (((u+z)^2/(t+v-x)-u^2/(t-x))+((w-z)^2/(y-(t+v))-w^2/(y-t))) := by
  rw [expand_cell _ _ hl',expand_cell _ _ hr',expand_cell _ _ hl,expand_cell _ _ hr]
  ring

/-- A difference bound for each of the two squared noise contributions.
It vanishes with the changes in increment and length. -/
theorem noise_change {u w r s m K : ℝ} (hm : 0 < m) (hr : m ≤ r) (hs : m ≤ s)
    (hu : |u| ≤ K) (hw : |w| ≤ K) :
    |w^2/s-u^2/r| ≤ 2*K*|w-u|/m + K^2*|s-r|/m^2 := by
  have hr' := hm.trans_le hr
  have hs' := hm.trans_le hs
  have hk := (abs_nonneg u).trans hu
  have hsum : |w+u| ≤ 2*K := (abs_add_le w u).trans (by linarith)
  rw [show w^2/s-u^2/r = (w+u)*(w-u)/s + u^2*(r-s)/(s*r) by field_simp; ring]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_div,abs_mul,abs_of_pos hs']
    gcongr
  · rw [abs_div,abs_mul,abs_pow,abs_sub_comm r s,abs_of_pos (mul_pos hs' hr'),sq m]
    gcongr

end CutAudit
end OracleCount.Penalised.Extreme.Fast
