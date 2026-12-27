module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic

/-! Finite inequalities behind the Gaussian tilt comparison in cart-tilt.md.
The integration by parts step and probability limits are on paper. -/

noncomputable section
@[expose] public section
namespace OracleCount.Cart.Tilt

variable {ι : Type*} [Fintype ι]

/-- The variation of the softmax on a single sample is controlled by
the pairwise increment variances. The common λ/2 is omitted. -/
theorem variation (p x : ι → ℝ) (D : ι → ι → ℝ) {c : ℝ}
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) (hc : 0 ≤ c)
    (hd : ∀ i j, c * |x i - x j| ≤ D i j) :
    c * ∑ i, p i * |x i - ∑ j, p j * x j| ≤
      ∑ i, ∑ j, p i * p j * D i j := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hx : x i - ∑ j, p j * x j = ∑ j, p j * (x i - x j) := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hs, one_mul]
  rw [hx]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (Finset.abs_sum_le_sum_abs _ _) (hp i)) hc).trans ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [abs_mul, abs_of_nonneg (hp j)]
  linarith only [mul_le_mul_of_nonneg_left (hd i j) (mul_nonneg (hp i) (hp j))]

/-- Symmetrize the covariance expression obtained after Gaussian
integration by parts. -/
theorem covariance (p : ι → ℝ) (C : ι → ι → ℝ) (hs : ∑ i, p i = 1) :
    (∑ i, ∑ j, p i * p j * (C i i + C j j - 2*C i j)) =
    2 * ∑ i, p i * (C i i - ∑ j, p j * C i j) := by
  have step (i : ι) :
      (∑ j, p i * p j * (C i i + C j j - 2*C i j)) =
      p i * C i i + p i * (∑ j, p j * C j j) -
        2 * (p i * ∑ j, p j * C i j) := by
    calc
      _ = ∑ j, (p j * (p i * C i i) + p i * (p j * C j j) -
          2 * (p i * (p j * C i j))) := by
        apply Finset.sum_congr rfl
        intros
        ring
      _ = _ := by
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
          hs, one_mul, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
  simp only [step]
  simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [← Finset.sum_mul, hs, one_mul, ← Finset.mul_sum]
  ring

/-- Trade a quarter of the deterministic loss for a quadratic penalty.
G is the winner's noise, G₀ the noise at the nearest reference site. -/
theorem penalty {G G₀ loss ε M : ℝ}
    (hw : loss ≤ G - G₀ + ε) (hm : G - loss/4 ≤ M) :
    3/4*G ≤ M + ε/4 - G₀/4 := by linarith

theorem tangent {κ : ℝ} (hk : 0 < κ) (q z : ℝ) :
    q*|z| - 2*q^2/κ ≤ κ*z^2/8 := by
  field_simp
  nlinarith [sq_nonneg (κ*|z|-4*q), congrArg (fun x => κ^2*x) (sq_abs z)]

/-- The explicit tilt coefficient and its conversion to a slope budget. -/
theorem constants :
    (4/(3*0.79) : ℝ)*(2*0.45^2/0.46 + 3*1.03/(4*0.45)) < 4.4 ∧
    (4.4/0.989 : ℝ) < 4.45 := by norm_num

end OracleCount.Cart.Tilt
