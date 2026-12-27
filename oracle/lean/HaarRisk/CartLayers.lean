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

end OracleCount.Cart.Layers
