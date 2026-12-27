module
public import HaarRisk.CartLong
import Mathlib.Tactic

/-! Repeated recovery of paired CART addresses. The probability estimates
for a single block are hypotheses, see oracle/notes/cart-recovery.md.
We multiply the potential there by 100 times the square root of log R. -/

noncomputable section
@[expose] public section
namespace OracleCount.Cart.Recovery
open Long

/-- Centering at half the old discrepancy isolates the small errors from
the two proportions and from the window increments. -/
theorem side_error (r s a b x y : ℝ) :
    |r*(a-x) - s*(b-y)| ≤ |a-b|/2 + |x-y|/2 +
      |r-1/2| * |a-x| + |s-1/2| * |b-y| := by
  have h : r*(a-x) - s*(b-y) =
      ((a-b)/2 - (x-y)/2) + (r-1/2)*(a-x) - (s-1/2)*(b-y) := by ring
  rw [h]
  refine (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl |>.trans ?_)
  simp only [abs_mul]
  have ht := abs_sub ((a-b)/2) ((x-y)/2)
  rw [abs_div, abs_div (x-y), abs_of_pos (by norm_num : (0:ℝ) < 2)] at ht
  linarith

/-- Iteration before an alignment attempt, with a uniform additive error. -/
theorem halve (d : ℕ → ℝ) {e : ℝ} (he : 0 ≤ e)
    (step : ∀ i, d (i+1) ≤ d i / 2 + e) (n : ℕ) :
    d n ≤ d 0 / 2^n + 2*e := by
  induction n with
  | zero => simp; linarith
  | succ n ih =>
    rw [pow_succ, ← div_div]
    linarith [step n]

/-- x = 2^(-t), y = 1/sqrt(V), h = log R, a = sqrt(h).
The discrepancy d includes the indicator of the pair still being open. -/
structure Block (h a x y p d p' d' : ℝ) : Prop where
  prob : p' ≤ (200*h*x + 5000*h*y)*p + 4*x*y*d
  gap : d' ≤ x*d + 40000*h*a*y*p

def potential (a p d : ℝ) := 100*a*p + d

def factor (h x y : ℝ) := 200*h*x + 6000*h*y

theorem contract {h a x y p d p' d' : ℝ}
    (hh : 1 ≤ h) (ha : 0 ≤ a) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hsmall : 400*a*y ≤ 1) (hp : 0 ≤ p) (hd : 0 ≤ d)
    (step : Block h a x y p d p' d') :
    potential a p' d' ≤ factor h x y * potential a p d := by
  have h0 : 0 ≤ h := by linarith
  have hc : 400*a*x*y+x ≤ factor h x y := by
    unfold factor
    linarith [mul_le_mul_of_nonneg_right hsmall hx,
      mul_le_mul_of_nonneg_right hh hx, mul_nonneg h0 hy]
  unfold potential
  calc
    _ ≤ 100*a*((200*h*x + 5000*h*y)*p + 4*x*y*d) +
        (x*d + 40000*h*a*y*p) :=
      add_le_add (mul_le_mul_of_nonneg_left step.prob (by positivity)) step.gap
    _ = factor h x y * (100*a*p) + (400*a*x*y+x)*d - 60000*h*a*y*p := by
      unfold factor
      ring
    _ ≤ _ := by
      rw [mul_add (factor h x y)]
      exact (sub_le_self _ (by positivity)).trans
        (add_le_add le_rfl (mul_le_mul_of_nonneg_right hc hd))

/-- Allow the length and terminal scale of each block to vary. -/
theorem retry {h a : ℝ} (hh : 1 ≤ h) (ha : 0 < a)
    (p d x y : ℕ → ℝ) (hp : ∀ i, 0 ≤ p i) (hd : ∀ i, 0 ≤ d i)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (hs : ∀ i, 400*a*y i ≤ 1) (hinit : p 0 ≤ 1) (hgap : d 0 = 0)
    (step : ∀ i, Block h a (x i) (y i) (p i) (d i) (p (i+1)) (d (i+1)))
    (n : ℕ) :
    p n ≤ ∏ i ∈ Finset.range n, factor h (x i) (y i) := by
  suffices potential a (p n) (d n) ≤
      100*a * ∏ i ∈ Finset.range n, factor h (x i) (y i) by
    apply le_of_mul_le_mul_left _ (show 0 < 100*a by positivity)
    exact (le_add_of_nonneg_right (hd n)).trans this
  induction n with
  | zero =>
    simp only [potential, hgap, add_zero, Finset.range_zero, Finset.prod_empty]
    exact mul_le_mul_of_nonneg_left hinit (by positivity)
  | succ n ih =>
    have h0 : 0 ≤ h := by linarith
    have f : 0 ≤ factor h (x n) (y n) :=
      add_nonneg (mul_nonneg (by positivity) (hx n)) (mul_nonneg (by positivity) (hy n))
    refine (contract hh ha.le (hx n) (hy n) (hs n) (hp n) (hd n) (step n)).trans ?_
    rw [Finset.prod_range_succ, ← mul_assoc, mul_comm _ (factor h (x n) (y n))]
    exact mul_le_mul_of_nonneg_left ih f

/-- Base envelopes from the two schedules. The extra factor of two in
the first numerator covers rounding down the number of turns. -/
def branchBase : ℝ :=
  9*67^2*(400/2^29 + 6000/2^33)*(200/2^19 + 6000/2^24)

def costBase : ℝ :=
  4*10^5*89^4*(400/2^40 + 6000/2^44)*
    (200/2^26 + 6000/2^31)*(200/2^17 + 6000/2^22)

theorem budgets :
    (branchBase + 10^(-8 : ℤ))/(1-0.83) < 0.0003 ∧
    (costBase + 10^(-8 : ℤ))/(1-0.83) < 0.002 ∧
    (1/2 : ℝ)*(1+1/96)^12 < 0.83^3 := by
  norm_num [branchBase, costBase]

/-- Apply either numerical budget to a lower bound throughout its
starting octave. The whole Gaussian bound on the change is an input. -/
theorem gap {C : ℕ → Phase → ℝ} {c D δ : ℝ}
    (hD : 0 ≤ D) (hbudget : (D+10^(-8 : ℤ))/(1-0.83) < δ)
    (hstart : ∀ s, c ≤ C 0 s)
    (hdrop : ∀ n s, C n s - C (n+1) s ≤ (D+10^(-8 : ℤ))*0.83^n) :
    ∃ ε > 0, ∀ n s, c - δ + ε ≤ C n s := by
  refine finite_certificate (by positivity) (by norm_num) (by norm_num) hdrop
    (fun _ : Unit => Set.univ) (fun _ => c)
    (fun s => ⟨(), Set.mem_univ s⟩) (fun _ s _ => hstart s) ?_
  intro i
  linarith

end OracleCount.Cart.Recovery
