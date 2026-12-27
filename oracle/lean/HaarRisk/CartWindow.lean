module
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! Deterministic estimates for the shared window in cart-window.md.
All lengths here are divided by the nominal length s, heights by s².
The Brownian density and jump probability arguments remain on paper. -/

noncomputable section
@[expose] public section
namespace OracleCount.Cart.Window

/-- Change from the residual at zero to the winning height. -/
theorem height {v y f b H : ℝ} (hv : 0 < v) :
    b*v + (y+f)/v ≤ H ↔ y ≤ H*v-b*v^2-f := by
  rw [← le_sub_iff_add_le', div_le_iff₀ hv]
  constructor <;> intro h <;> linarith

/-- A uniform pointwise bound on the two normalized objective functions
also bounds the difference of their heights, even at different winners. -/
theorem maxima {ι : Type*} {f g : ι → ℝ} {a b : ι} {e : ℝ}
    (ha : ∀ i, f i ≤ f a) (hb : ∀ i, g i ≤ g b)
    (hd : ∀ i, |f i - g i| ≤ e) : |f a - g b| ≤ e := by
  rw [abs_le]
  constructor
  · linarith [(abs_le.mp (hd b)).1, ha b]
  · linarith [(abs_le.mp (hd a)).2, hb a]

/-- Compare products by changing one factor at a time. -/
theorem products (a b c d : ℝ) : |a*b - c*d| ≤ |a-c| * |b| + |c| * |b-d| := by
  rw [← abs_mul, ← abs_mul, show a*b - c*d = (a-c)*b + c*(b-d) by ring]
  exact abs_add_le _ _

/-- The normalized pointwise bound for 4H/l². Here j = s²/(l² v),
y = sqrt(h)/s^(3/2), B is the residual divided by s². -/
theorem height_error {v v' B B' j j' y P E d : ℝ}
    (hy : 0 ≤ y) (hy' : y ≤ 1/32768) (hp : 0 ≤ P) (he : 0 ≤ E) (hd : 0 ≤ d)
    (hv : |v-v'| ≤ 0.1*P) (hb : |B-B'| ≤ E + 4*y*P) (hb' : |B'| ≤ 8*y)
    (hj : |j| ≤ 1.06) (hj' : |j-j'| ≤ 2.3*d + 0.11*P) :
    |(v/2 + 4*B*j) - (v'/2 + 4*B'*j')| ≤ 0.06*P + 5*E + 80*y*d := by
  have hu := (products B j B' j').trans (add_le_add
    (mul_le_mul hb hj (abs_nonneg _) (by positivity))
    (mul_le_mul hb' hj' (abs_nonneg _) (by positivity)))
  rw [show v/2 + 4*B*j - (v'/2 + 4*B'*j') = (v-v')/2 + 4*(B*j - B'*j') by ring]
  apply (abs_add_le _ _).trans
  rw [abs_div, abs_mul]
  norm_num
  linarith [mul_le_mul_of_nonneg_right hy' hp, mul_nonneg hy hd]

/-- Transfer the height error to the ratio in the supporting slope.
Here a and b are the reciprocal geometric factors 1/v. -/
theorem ratio_error {k k' a b P E m : ℝ} (hp : 0 ≤ P) (he : 0 ≤ E) (hm : 0 ≤ m)
    (hk : |k-k'| ≤ 0.06*P + 5*E + 80*m) (hk' : |k'| ≤ 0.502)
    (ha : |a| ≤ 1.01) (hab : |a-b| ≤ 0.11*P) :
    |k*a-k'*b| ≤ 0.13*P + 6*E + 90*m := by
  apply (products k a k' b).trans
  linarith [mul_le_mul hk ha (abs_nonneg _) (by positivity),
    mul_le_mul hk' hab (abs_nonneg _) (by norm_num)]

/-- Subtracting the supporting slopes costs only the discrepancies.
r, e, d below are r/s, |e|/s and d/s, and E denotes E/s². -/
theorem slope_error {r e d E y P a b z t k k' : ℝ}
    (hr : 0 ≤ r) (hr' : r ≤ 1/128)
    (he : 0 ≤ e) (hd : 0 ≤ d) (hE : 0 ≤ E) (hy : 0 ≤ y)
    (hp : P ≤ 1.03*e + 2.1*r*d)
    (ha : |a-b| ≤ 1.03*E + 4.2*y*d) (hz : |z| ≤ 2*r)
    (ht : |t| ≤ e) (hk' : |1-k'| ≤ 1)
    (hk : |k-k'| ≤ 0.13*P + 6*E + 90*y*d) :
    |(-a-z+k*z) - (-b-(z+t)+k'*(z+t))| ≤
      2*e + 2*E + 8*y*d + 2*r^2*d := by
  rw [show -a-z+k*z - (-b-(z+t)+k'*(z+t)) =
      -(a-b) + (1-k')*t + (k-k')*z by ring]
  apply (abs_add_le _ _).trans
  apply (add_le_add (abs_add_le _ _) le_rfl).trans
  rw [abs_neg, abs_mul, abs_mul]
  have h1 := mul_le_mul hk' ht (abs_nonneg _) (by norm_num)
  have h2 := mul_le_mul hk hz (abs_nonneg _) ((abs_nonneg _).trans hk)
  linarith [mul_le_mul_of_nonneg_left hp hr, mul_le_mul_of_nonneg_right hr' he,
    mul_le_mul_of_nonneg_right hr' hE, mul_le_mul_of_nonneg_right hr' (mul_nonneg hy hd),
    mul_nonneg (sq_nonneg r) hd, mul_nonneg hy hd]

/-- The rough part cancels. If both tilted objectives of the first
experiment pick x, the second one cannot pick another point y. -/
theorem same_winner {x y t : ℝ} {V f g : ℝ → ℝ}
    (lo : V y + f y - t*y ≤ V x + f x - t*x)
    (hi : V y + f y + t*y ≤ V x + f x + t*x)
    (win : V x + g x ≤ V y + g y)
    (slope : y ≠ x → g y - g x - (f y - f x) < t*|y-x|) : y = x := by
  by_contra h
  specialize slope h
  rcases lt_or_gt_of_ne h with hl|hr
  · rw [abs_of_neg (sub_neg.mpr hl)] at slope
    linarith
  · rw [abs_of_pos (sub_pos.mpr hr)] at slope
    linarith

end OracleCount.Cart.Window
