module
public import HaarRisk.CartLong
import Mathlib.Tactic

/-! One-pass comparisons in cart-cancel.md. All probability bounds and
moment estimates are hypotheses. Error budgets are multiplied by R. -/

noncomputable section
@[expose] public section
namespace OracleCount.Cart.Cancel
open Long

/-- The difference of the two retained lengths in coordinates measured
from the retained endpoint. The sign of the window coordinate is chosen
towards the other endpoint. -/
theorem retained (l l' z e : ℝ) :
    (l/2 + z) - (l'/2 + e + z) = (l-l')/2 - e := by ring

theorem centered {d : ℕ → ℝ} (step : ∀ j, d (j+1) = d j/2) (n : ℕ) :
    d n = d 0 / 2^n := by
  induction n with
  | zero => simp
  | succ n ih => rw [step, ih, pow_succ]; ring

/-- Bound the sum of changes in the two outer gap lengths. The
two strip widths in A are a,b and those in B are a',b'. -/
theorem exterior (l l' a a' b b' w e : ℝ) (he : 2*|e| ≤ |l-l'|) :
    |(l/2-w-a) - (l'/2+e-w-a')| + |(l/2-w-b) - (l'/2-e-w-b')| ≤
      2*|l-l'| + |a-a'| + |b-b'| := by
  rw [show l/2-w-a - (l'/2+e-w-a') = (l-l')/2-e-(a-a') by ring,
      show l/2-w-b - (l'/2-e-w-b') = (l-l')/2+e-(b-b') by ring]
  apply (add_le_add (abs_sub _ _) (abs_sub _ _)).trans
  have h₁ := abs_sub ((l-l')/2) e
  have h₂ := abs_add_le ((l-l')/2) e
  rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)] at h₁ h₂
  linarith

/-- In the conditional Gaussian log derivative put m = D/g,
q = 1/a - 1/g and P/a = m + σZ. -/
theorem log_derivative (m σ Z q : ℝ) (hq : σ^2 = q) :
    ((m + σ*Z)^2 - m^2 - q)/2 = q*(Z^2-1)/2 + m*σ*Z := by
  rw [← hq]
  ring

/-- Sum (4) and (5) up to first failure. Here a = A_s, b = A_s √(h/s),
c = A_s r²/s, and t = u^(5/2). The last shift is charged separately. -/
theorem accumulate {n : ℕ} {h u t stale last : ℝ}
    (a b c draw escape err : ℕ → ℝ)
    (hh : 0 ≤ h) (hu : 8*u ≤ h) (ht : 1.69*t ≤ h)
    (hs : stale ≤ 124*h) (hl : last ≤ 1080*(1127*u+1245*t))
    (ha : ∑ j ∈ Finset.range n, a j ≤ 2.4*h)
    (hb : ∑ j ∈ Finset.range n, b j ≤ 0.12*u+0.108*t)
    (hc : ∑ j ∈ Finset.range n, c j ≤ 0.138*u+0.304*t)
    (hd : ∑ j ∈ Finset.range n, draw j ≤ 300*h)
    (he : ∑ j ∈ Finset.range n, escape j ≤ h)
    (step : ∀ j < n, err j ≤ draw j + escape j +
      60*(24*a j + 72*b j + 18*c j)) :
    stale + last + ∑ j ∈ Finset.range n, err j ≤ 10^6*h := by
  have hsum := Finset.sum_le_sum (s := Finset.range n)
    (fun j hj => step j (Finset.mem_range.mp hj))
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  linarith

/-- The two length-normalized costs are bounded on surviving addresses.
p is the failure probability and y is u². -/
theorem clipped {h R p y B C : ℝ} (hr : 1 ≤ R) (hh : 1 ≤ h) (hy : 1 ≤ y)
    (hp : p ≤ 10^6*h/R)
    (hb : B ≤ 9*p + 40/R^6) (hc : C ≤ 60*y*p + 10^4/R^3) :
    B ≤ 9100000*h/R ∧ C ≤ 61000000*(y*h)/R := by
  have hR : 0 < R := by linarith
  have h6 : 40/R^6 ≤ 40/R :=
    div_le_div_of_nonneg_left (by norm_num) hR (le_self_pow₀ hr (by decide))
  have h3 : (10:ℝ)^4/R^3 ≤ 10^4/R :=
    div_le_div_of_nonneg_left (by norm_num) hR (le_self_pow₀ hr (by decide))
  constructor
  · apply hb.trans
    refine (add_le_add (mul_le_mul_of_nonneg_left hp (by norm_num : (0:ℝ) ≤ 9)) h6).trans ?_
    field_simp
    linarith
  · apply hc.trans
    have hy' : 0 ≤ y := by linarith
    refine (add_le_add (mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ 60*y)) h3).trans ?_
    field_simp
    nlinarith

/-- Envelopes for h^(5/3) at h = 40 and 46 are 470 and 600.
The first two rows of the table have no fractional powers. -/
theorem budgets :
    (1/2 : ℝ)*(25/24)^2 < 0.55 ∧
    (9100000*33/2^33 : ℝ)/(1-0.55) < 0.08 ∧
    (9100000*42/2^42 : ℝ)/(1-0.55) < 0.0003 ∧
    (40:ℝ)^5 < 470^3 ∧ (46:ℝ)^5 < 600^3 ∧
    (61000000*470/2^40 : ℝ)/(1-0.55) < 0.06 ∧
    (61000000*600/2^46 : ℝ)/(1-0.55) < 0.002 := by norm_num

/-- At R = 2^33 a uniform lower bound on the capped score of 3.09
would suffice. The lower bound and the drop estimates remain inputs. -/
theorem branch_gap {B C : ℕ → Phase → ℝ}
    (hstart : ∀ s, 3.09 ≤ B 0 s)
    (hdrop : ∀ n s, B n s - B (n+1) s ≤ (9100000*33/2^33 : ℝ)*0.55^n)
    (hcost : ∀ n s, B n s ≤ C n s) :
    ∃ ε > 0, ∀ n s, 3.01 + ε ≤ C n s := by
  have h := finite_certificate (c := 3.01) (by norm_num) (by norm_num)
    (by norm_num) hdrop (fun _ : Unit => Set.univ) (fun _ => 3.09)
    (fun s => ⟨(), Set.mem_univ s⟩) (fun _ s _ => hstart s) (by intro i; norm_num)
  obtain ⟨ε, he, hb⟩ := h
  exact ⟨ε, he, fun n s => (hb n s).trans (hcost n s)⟩

end OracleCount.Cart.Cancel
