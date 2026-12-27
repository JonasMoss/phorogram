module
public import HaarRisk.CartLayers
import Mathlib.Tactic

/-! A one-sided parent constraint on a selected CART child. The
probability calculation is in cart-parent.md. -/

noncomputable section
@[expose] public section
namespace OracleCount.Cart.Parent

/-- The longer child's midpoint and all points before it remain
in the parent's search interval, measuring from the winning split. -/
theorem reach {p x : ℝ} (hp : p ∈ Set.Icc (1/2:ℝ) (3/4))
    (hx : x ∈ Set.Icc (0:ℝ) (1/2)) :
    p*(1-x) ∈ Set.Icc (1/4:ℝ) (3/4) := by
  have hp' : 0 ≤ p := by linarith [hp.1]
  constructor <;> nlinarith [hp.1,hp.2,hx.1,hx.2]

/-- Push the winning inequality into child chord coordinates. Here
r and r₀ are the two parent radii divided by the child's square root. -/
theorem transfer {r r₀ z y x u : ℝ} (hr : 0 < r)
    (h : u*r + ((1-x)*r₀*z+y/2)/r ≤ u*r₀+z) :
    y ≤ 2*(r-(1-x)*r₀)*z+2*u*r*(r₀-r) := by
  rw [← le_sub_iff_add_le', div_le_iff₀ hr] at h
  linarith

theorem radius {p x r r₀ : ℝ} (hx : x ∈ Set.Icc (0:ℝ) (1/2))
    (hr : 0 < r) (hr₀ : 0 < r₀)
    (hs : r^2 = (1-x)*(1-p+p*x)) (hs₀ : r₀^2 = 1-p) :
    0 ≤ r-(1-x)*r₀ ∧ 2*(r-(1-x)*r₀)*r₀ ≤ x := by
  have h₁ : 0 < 1-x := by linarith [hx.2]
  have h₂ : (r-(1-x)*r₀)*(r+(1-x)*r₀) = x*(1-x) := by
    linarith [congrArg (fun t : ℝ => (1-x)^2*t) hs₀]
  have h₃ : 0 < r+(1-x)*r₀ := by positivity
  have h₄ : 0 ≤ r-(1-x)*r₀ :=
    nonneg_of_mul_nonneg_left (h₂.ge.trans' (mul_nonneg hx.1 h₁.le)) h₃
  refine ⟨h₄, le_of_mul_le_mul_right ?_ h₁⟩
  linarith [sq_nonneg (r-(1-x)*r₀)]

/-- The upper boundary through the midpoint, before linearization. -/
theorem probe {p x r r₀ z t a y : ℝ} (hp : 0 < p)
    (hx : x ∈ Set.Icc (0:ℝ) (1/2)) (hr : 0 < r) (hr₀ : 0 < r₀)
    (hs : r^2 = (1-x)*(1-p+p*x)) (hs₀ : r₀^2 = 1-p)
    (ha : 0 ≤ a) (ht : 0 ≤ t) (hz : z ≤ t)
    (hy : y ≤ 2*(r-(1-x)*r₀)*z+2*(2*a/p)*r*(r₀-r)) :
    y ≤ 4*x*(t/(4*r₀)+a/2*(1/p-7/4)+a*(4*x-1)/8) := by
  obtain ⟨hc,hc'⟩ := radius hx hr hr₀ hs hs₀
  have hn : 2*(r-(1-x)*r₀)*z ≤ x*t/r₀ := by
    rw [le_div_iff₀ hr₀]
    linarith [mul_le_mul_of_nonneg_right hc' ht,
      mul_le_mul_of_nonneg_left hz (mul_nonneg hc hr₀.le)]
  have hd : 2*r*(r₀-r) ≤ x*(1-2*p+p*x) := by
    linarith [sq_nonneg (r-r₀)]
  apply hy.trans
  calc
    _ ≤ x*t/r₀ + 2*a/p*(x*(1-2*p+p*x)) := by
      linarith [mul_le_mul_of_nonneg_left hd (div_nonneg (by positivity : 0 ≤ 2*a) hp.le)]
    _ = _ := by field_simp; ring

/-- On the first quarter the correction has nonpositive sign. -/
theorem collar {x a h y : ℝ} (hx : x ∈ Set.Icc (0:ℝ) (1/4)) (ha : 0 ≤ a)
    (hb : y ≤ 4*x*(h+a*(4*x-1)/8)) : y ≤ 4*x*h := by
  have h : a*(4*x-1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ha (by linarith [hx.2])
  exact hb.trans (mul_le_mul_of_nonneg_left (by linarith) (by linarith [hx.1]))

/-- Above the threshold the raw children suffice. The payment is at
least min(g,t²) on agreement and on a large negative switch. -/
theorem escape {b c k g t z q : ℝ} (ht : 0 ≤ t) (hz : t < z)
    (hc : b+c ≤ k+g) (hc' : b+c ≤ k+t^2) (hq : min g (z^2) ≤ q) :
    b+c ≤ k+q := by
  have h : b+c-k ≤ min g (z^2) :=
    le_min (by linarith) (by nlinarith)
  linarith

theorem no_small {a h t z m : ℝ} (ha : 0 ≤ a) (hh : 0.866 ≤ h) (ht : 0 ≤ t)
    (hz : t < z) (hm : m = a*h+z) : 0.289*a < m := by nlinarith

/-- Loss for a small negative switch is paid inside the earlier cap. -/
theorem inside {w q s a b p loss : ℝ}
    (hw : 0 < w) (hp : 0 ≤ p) (hs : s ≤ loss*p)
    (ha : a*w ≤ b) (hb : b*p ≤ (q+s)*w) : (a-loss)*p ≤ q := by
  apply le_of_mul_le_mul_right _ hw
  linarith [mul_le_mul_of_nonneg_right ha hp, mul_le_mul_of_nonneg_right hs hw.le]

/-- The mass excluded by a further upper test can be subtracted from
the denominator if the low-maximum witness already passes that test. -/
theorem remove {a m d b e : ℝ} (ha : 0 ≤ a)
    (hd : d+e ≤ b) (hm : a*(b-e) ≤ m) : a*d ≤ m :=
  (mul_le_mul_of_nonneg_left (by linarith : d ≤ b-e) ha).trans hm

/-- Below the parent threshold, the improved child values
can pay all layers up to the new cap from their ordinary gain. -/
theorem budget {c b k raw g t : ℝ} (hk : raw ≤ k)
    (hc : b+c ≤ raw+min g (t^2)) :
    b+c ≤ k+g ∧ b+c ≤ raw+t^2 := by
  constructor <;> linarith [min_le_left g (t^2),min_le_right g (t^2)]

/-- Consequence of the two numerical bounds. Cost excludes root noise.
The offset is charged once, even in the limit of large roots. -/
theorem restore {R L cost : ℝ} (hl : 3.63 ≤ L) (hc : 0 ≤ cost)
    (hs : 3 ≤ R → R ≤ 24 → 0.9482*R ≤ L*cost)
    (hb : 24 ≤ R → 1.0214*R-L*0.259 ≤ L*cost) :
    1.0214*R < L*(cost+1) := by
  rcases le_total 24 R with h|h
  · linarith [hb h]
  rcases le_total 3 R with k|k
  · linarith [hs k h]
  · linarith [mul_nonneg (show 0 ≤ L by linarith) hc]

end OracleCount.Cart.Parent
