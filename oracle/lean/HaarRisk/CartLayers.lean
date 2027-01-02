module
public import HaarRisk.CartMidpoint
import Mathlib.Tactic

/-! Coupled layer bounds for the signed CART score. See cart-layers.md.
The variables p are probabilities of nested upper tests. -/

noncomputable section
@[expose] public section
namespace OracleCount.Cart.Layers

/-- On agreement with low noise, cap all the raw ordinates using
the maximum of a quadratic on [0.866,1]. -/
theorem envelope {A r h : ℝ} (ha : 0 < A) (hh : 0.866 ≤ h) :
    h*(r+A*(1-h)) ≤
      if r ≤ 0.732*A then 0.866*(r+0.134*A) else (A+r)^2/(4*A) := by
  split
  next hr =>
    nlinarith [mul_nonneg (sub_nonneg.mpr hh) (sub_nonneg.mpr hr),
      mul_nonneg ha.le (sq_nonneg (h-0.866))]
  next =>
    rw [le_div_iff₀ (by positivity : 0 < 4*A)]
    nlinarith [sq_nonneg (A+r-2*A*h)]

/-- A decreasing witness inside an earlier cap, by positive association
there. No division by the selected mass of that cap is required. -/
theorem inside {f d u a p v : ℝ} (hf : 0 < f) (hu : 0 < u) (hp : 0 ≤ p)
    (hv : v*f ≤ d) (hassoc : d*p ≤ a*f) : v*(p/u) ≤ a/u := by
  rw [← mul_div_assoc,div_le_div_iff_of_pos_right hu]
  apply le_of_mul_le_mul_right _ hf
  linarith [mul_le_mul_of_nonneg_right hv hp]

/-- Allocate part of layer j to cap i. The assignment consumes u units
of the row, and the resulting credit consumes v units of the column. -/
theorem entry {u v a p q b : ℝ} (hu : 0 ≤ u) (hp : 0 ≤ p) (hv : v ≤ u*a)
    (h : a*p ≤ q-b) : v*p ≤ u*(q-b) := by
  linarith [mul_le_mul_of_nonneg_right hv hp,mul_le_mul_of_nonneg_left h hu]

/-- A feasible assignment certifies a weighted lower sum for any cap
probabilities p. Use this theorem separately on each prefix. -/
theorem assign {ι : Type*} (s : Finset ι) (w p q : ι → ℝ) (u v : ι → ι → ℝ)
    (hp : ∀ i ∈ s, p i ≤ 1) (hq : ∀ j ∈ s, 1-p j ≤ q j)
    (hr : ∀ j ∈ s, ∑ i ∈ s, u j i ≤ w j)
    (hc : ∀ i ∈ s, ∑ j ∈ s, v j i ≤ w i)
    (he : ∀ j ∈ s, ∀ i ∈ s, v j i*p i ≤ u j i*(q j-(1-p j))) :
    ∑ j ∈ s, ∑ i ∈ s, v j i ≤ ∑ j ∈ s, w j*q j := by
  have row : ∑ j ∈ s, ∑ i ∈ s, v j i*p i ≤ ∑ j ∈ s, w j*(q j-(1-p j)) := by
    refine Finset.sum_le_sum fun j hj => ?_
    apply (Finset.sum_le_sum (he j hj)).trans
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hr j hj) (sub_nonneg.mpr (hq j hj))
  have col : ∑ j ∈ s, ∑ i ∈ s, v j i*(1-p i) ≤ ∑ i ∈ s, w i*(1-p i) := by
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hc i hi) (sub_nonneg.mpr (hp i hi))
  have total := add_le_add row col
  simp only [← Finset.sum_add_distrib] at total
  convert total using 1
  · exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  · exact Finset.sum_congr rfl fun i _ => by ring

/-- Interpolate two certified prefixes. A final layer need only be
paid up to its actual width, even when its full width was used to
compute the assignment. -/
theorem interpolate {x y a b t : ℝ} (hx : x ≤ a) (hy : x+y ≤ a+b)
    (ht : t ∈ Set.Icc (0:ℝ) 1) : x+t*y ≤ a+t*b := by
  linarith [mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr ht.2),
    mul_le_mul_of_nonneg_left hy ht.1]

/-- If the midpoint is low, a low-noise winner on the near part of
either side has to hit the horizontal part of the boundary. -/
theorem near {a r d H Hd z m : ℝ} (hr : 0 ≤ r) (hh : 0 ≤ H) (hd : H ≤ Hd)
    (hm : r+a*d^2/2 ≤ m) (hz : z^2 ≤ r^2) :
    a*d^2/2-r*(Hd-1) ≤ H*z+m := by
  have h : -r ≤ z := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h hh,mul_le_mul_of_nonneg_left hd hr]

/-- The horizontal boundary meets the ray of Midpoint.far_witness. -/
theorem join {a r d t H : ℝ} (ht : t*(1-d) = 2*d)
    (hh : 1 ≤ H) (he : H^2 = 1+t) :
    (a*d*(1-d)/4-r/(H+1))*t = a*d^2/2-r*(H-1) := by
  have h : t/(H+1) = H-1 := by
    rw [div_eq_iff (by linarith : H+1 ≠ 0)]
    nlinarith
  rw [sub_mul,div_mul_eq_mul_div r (H+1),mul_div_assoc r t,h]
  linarith [congrArg (fun x : ℝ => a*d*x) ht]

/-- Reflection on the near bridge and on the time-inverted far
motion gives equal factors when conditioned at the junction. -/
theorem reflect {t b w : ℝ} :
    2*b*(b-w)/t = 2*(b/t)*(b-w) := by ring

/-- Truncated normal integration of the squared survival factor.
The third term uses the lower Mills ratio at three times the radius. -/
theorem mills {x p q g tail : ℝ}
    (hm : p*3*x/(1+9*x^2) ≤ g*tail) :
    1-3*q + p*3*x/(1+9*x^2) ≤ (1-q)-2*q+g*tail := by
  linarith

/-- Restore both child table values before asking if a charge fails.
The cap c is the minimum sum including gain minus the child floor b. -/
theorem child_failure {b c k g z x : ℝ} (hc : b+c ≤ k+g) (hx : x ≤ c)
    (hf : k+min g (z^2) < b+x) : z^2 < x-(k-b) := by
  rcases le_total g (z^2) with h|h
  · rw [min_eq_left h] at hf
    linarith
  · rw [min_eq_right h] at hf
    linarith

theorem switch_floor {b c k g A x : ℝ} (hc : b+c ≤ k+g) (hx : x ≤ c-7*A^2/12) :
    b+x ≤ k+(g-7*A^2/12) := by linarith

/-- A low-noise winner in a group of displacements gives two distinct
radii, one for the witness and one for the maximum contrast. -/
theorem displaced {A a h d y z r : ℝ} (ha : 0 ≤ a) (ha' : a ≤ A)
    (hd : 0 ≤ d) (hy : d ≤ y) (hh : h^2 = 1-y^2) (hh' : 0 < h)
    (hr : 0 ≤ r) (hz : z^2 < r^2) :
    -(1-d^2/2)*r < h*z ∧ A*h+z < A+(r-a*d^2/2) := by
  have h₀ : h ≤ 1-d^2/2 := by
    nlinarith [sq_nonneg (h-1),pow_le_pow_left₀ hd hy 2]
  have hz' : -r < z := by nlinarith
  constructor
  · linarith [mul_lt_mul_of_pos_left hz' hh',mul_le_mul_of_nonneg_right h₀ hr]
  · have hz'' : z < r := by nlinarith
    linarith [mul_le_mul_of_nonneg_left h₀ (ha.trans ha'),
      mul_le_mul_of_nonneg_right ha' (sq_nonneg d)]

/-- Numerical implication of the table bounds with the root noise
restored. Here cost is the unnormalised expectation excluding that noise. -/
theorem restore {R L cost : ℝ} (hl : 3.63 ≤ L) (hc : 0 ≤ cost)
    (hs : 3 ≤ R → R ≤ 24 → 0.9408*R ≤ L*cost)
    (hb : 24 ≤ R → 1.0016*R-L*0.259 ≤ L*cost) :
    1.0016*R < L*(cost+1) := by
  rcases le_total 24 R with h|h
  · linarith [hb h]
  rcases le_total 3 R with k|k
  · linarith [hs k h]
  · linarith [mul_nonneg (show 0 ≤ L by linarith) hc]

end OracleCount.Cart.Layers
