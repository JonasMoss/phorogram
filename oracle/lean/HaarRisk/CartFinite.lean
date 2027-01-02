module
public import HaarRisk.CartDepth
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-! Deterministic bounds for a finite octave. See oracle/notes/cart-finite.md.
The curvature inequality and endpoint expectations remain hypotheses. -/

noncomputable section
@[expose] public section
namespace OracleCount.Cart.Long

/-- Under a uniform score error the true winner is in the enlarged
candidate set, even when we search over a continuum of fractions. -/
theorem candidate {α : Type*} {score approx : α → ℝ} {η : ℝ}
    (he : ∀ i, |score i - approx i| ≤ η) {i : α}
    (hi : ∀ j, score j ≤ score i) (j : α) :
    approx j - 2*η ≤ approx i := by
  linarith [(abs_le.mp (he i)).2, (abs_le.mp (he j)).1, hi j]

theorem noise_floor {z w η : ℝ} (he : |z-w| ≤ η) :
    (max 0 (|w|-η))^2 ≤ z^2 := by
  have h : max 0 (|w|-η) ≤ |z| := by
    apply max_le (abs_nonneg _)
    linarith [abs_sub_abs_le_abs_sub w z, abs_sub_comm z w]
  exact (pow_le_pow_left₀ (le_max_left _ _) h 2).trans_eq (sq_abs z)

/-- The infimum over admissible approximate cuts pays at most the
displayed charge at the true cut. It suffices to supply that inequality
at each node, with no independence between the errors. -/
theorem band_lower {α : Type*} (G : Depth.Growth α)
    (w η : α → ℝ) (U : ℕ → α → ℝ)
    (he : ∀ i, |G.noise i - w i| ≤ η i)
    (hzero : ∀ i, U 0 i ≤ 0)
    (hstep : ∀ n i, U (n+1) i ≤ min (G.bias i)
      ((max 0 (|w i|-η i))^2 + U n (G.left i) + U n (G.right i)))
    (n : ℕ) {i : α} {cost : ℝ} (hc : Depth.Pays G i cost) : U n i ≤ cost := by
  refine le_trans ?_ (Depth.any_pruning G hc n)
  clear hc
  induction n generalizing i with
  | zero => exact hzero i
  | succ n ih =>
    rw [Depth.lower]
    exact (hstep n i).trans (min_le_min le_rfl
      (add_le_add (add_le_add (noise_floor (he i)) ih) ih))

/-- Numerical allowance for the interpolation of F - 3.20 x,
including the curvature of x as a function of the signal. -/
theorem curvature_budget {b : ℝ} (hb : 32 ≤ b) :
    2 + 4*Real.sqrt (8*b) + 4*b + 3.20/(18*b^2) < 6.4*b := by
  have hp : 0 < b := by linarith
  have hs : Real.sqrt (8*b) ≤ b/2 := by
    apply (Real.sqrt_le_iff).mpr
    exact ⟨by positivity, by nlinarith⟩
  have ht : (3.20 : ℝ)/(18*b^2) ≤ 1 := by
    rw [div_le_iff₀ (by positivity : 0 < 18*b^2)]
    nlinarith
  linarith

/-- A signal cell of width d, with relative location t. The variables
a and c are the two endpoint values of F - 3.20 x. -/
theorem cell_gap {b x F a c t d : ℝ} (hb : 32 ≤ b) (hx : b ≤ x)
    (ha : 0 ≤ a) (hc : 0 ≤ c) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hd : 0 ≤ d) (hd' : d ≤ 1/4)
    (hinterp : (1-t)*a + t*c -
      (2 + 4*Real.sqrt (8*b) + 4*b + 3.20/(18*b^2)) * (t*(1-t))*d^2/2 ≤
      F - 3.20*x) :
    3.15 < F/x := by
  have hp : 0 < b := by linarith
  have he : 0 ≤ 1-t := by linarith
  have h1 : t*(1-t) ≤ 1/4 := by nlinarith [sq_nonneg (t-1/2)]
  have h2 : d^2 ≤ (1/4 : ℝ)^2 := pow_le_pow_left₀ hd hd' _
  have h3 : (2 + 4*Real.sqrt (8*b) + 4*b + 3.20/(18*b^2)) * (t*(1-t))*d^2/2 <
      0.05*b := by
    calc
      _ ≤ (2 + 4*Real.sqrt (8*b) + 4*b + 3.20/(18*b^2)) * (1/4)*(1/4)^2/2 := by
        gcongr
      _ < _ := by linarith [curvature_budget hb]
  apply (lt_div_iff₀ (hp.trans_le hx)).mpr
  linarith [mul_nonneg he ha, mul_nonneg ht hc]

end OracleCount.Cart.Long
