import WindowCuts.Zone
import WindowCuts.GreedyMean

/-! # One node, for a fixed path outside

`cart_path` and `greedy_path` compare a windowed cut of a bin near [s,s+r] with a cut of [s,s+r] at its middle
that has a fresh standard normal noise. The errors are small in the mean, by the bound on the movement A of the
path in three short windows. -/

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace OracleCount.RandomCuts.WindowCuts
open Penalised.Local (Path)

variable {ε l s r a c t D B B' A ρ h m y z : ℝ} {W : Path}

/-- A constant that depends on l only. It is not optimized. -/
def big (l : ℝ) : ℝ := 100000*(1+l)^12

/-- An error of second order. -/
def small (ε r A : ℝ) : ℝ := r*A^2 + ε + ε*A^2

/-- An error of first order, for short bins smaller. -/
def rough (ε r A : ℝ) : ℝ := r^2*(√ε + r*A^2/√ε)

/-- Capped cost of a cut with noise y and cost t below. -/
def capStep (D B t y : ℝ) : ℝ := min D (min B (y^2+t))

theorem capStep_eq (ht : 0 ≤ t) (hm : 0 ≤ min D B) (y : ℝ) :
    capStep D B t y = min (min D B) t + min (√(max (min D B - t) 0)^2) (y^2) := by
  rw [Real.sq_sqrt (le_max_right _ _), capStep, ← min_assoc]
  have := sq_nonneg y
  rcases le_total (min D B) t with h | h
  · rw [max_eq_right (by linarith), min_eq_left h, min_eq_left (by linarith), min_eq_left this]; ring
  · rw [max_eq_left (by linarith), min_eq_right h, ← min_add_add_left]; congr 1 <;> ring

theorem capStep_lip (y : ℝ) : capStep D B t y ≤ capStep D B' t y + |B-B'| := by
  have h := le_abs_self (B-B')
  have h0 := abs_nonneg (B-B')
  unfold capStep
  rw [← min_add_add_right, ← min_add_add_right]
  exact min_le_min (by linarith) (min_le_min (by linarith) (by linarith))

theorem capStep_int {f : ℝ → ℝ} (hf : Measurable f) (hD : 0 ≤ D) (hB : 0 ≤ B) (ht : 0 ≤ t) :
    Integrable (fun z => capStep D B t (f z)) nor := by
  have : Measurable fun z => capStep D B t (f z) := by unfold capStep; fun_prop
  refine (integrable_const D).mono' this.aestronglyMeasurable (ae_of_all _ fun z => ?_)
  rw [Real.norm_of_nonneg (show 0 ≤ capStep D B t (f z) from le_min hD (le_min hB (by positivity)))]
  exact min_le_left _ _

/-- Sizes. -/
structure Sizes (ε l r A ρ h m : ℝ) : Prop where
  ε0 : 0 < ε
  l0 : 0 < l
  r0 : 0 < r
  rl : r ≤ l
  A0 : 0 ≤ A
  ρ0 : 0 ≤ ρ
  ρ1 : ρ^2 ≤ r^3
  h0 : 0 ≤ h
  h1 : h^2 ≤ r^3
  m1 : |m-1| ≤ 48*ε*l/r

theorem root_le (_ : 0 ≤ ρ) (hr : 0 < r) (hl : r ≤ l) (h : ρ^2 ≤ r^3) : ρ ≤ (1+l)*r ∧ ρ ≤ (1+l)^2 := by
  have l0 := hr.trans_le hl
  constructor
  · refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    calc ρ^2 ≤ r*r^2 := h.trans_eq (by ring)
      _ ≤ (1+l)^2*r^2 := by gcongr; nlinarith
      _ = _ := by ring
  · refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    calc ρ^2 ≤ r^3 := h
      _ ≤ (1+l)^3 := by gcongr; linarith
      _ ≤ (1+l)^4 := pow_le_pow_right₀ (by linarith) (by norm_num)
      _ = _ := by ring

theorem mono_pow {x : ℝ} (hx : 1 ≤ x) {i : ℕ} (hi : i ≤ 12) : x^i ≤ x^12 := pow_le_pow_right₀ hx hi

theorem Sizes.r_m (S : Sizes ε l r A ρ h m) : r*|m-1| ≤ 48*ε*(1+l) := by
  have := S.r0
  have := S.ε0
  calc r*|m-1| ≤ r*(48*ε*l/r) := by gcongr; exact S.m1
    _ = 48*ε*l := by field_simp
    _ ≤ _ := by gcongr; linarith

/-- Second order terms of the form that `even_shift` gives. -/
theorem Sizes.even (S : Sizes ε l r A ρ h m) {M : ℝ} (hM0 : 0 ≤ M) (hM : M ≤ 2*(1+l)^4) (hx : 0 ≤ ρ) :
    13*M*ρ*(1+ρ^2)*(A^2+|m-1|) ≤ 2600*(1+l)^10*(r*A^2+ε) := by
  have r0 := S.r0
  have e0 := S.ε0
  have A0 := S.A0
  have q := root_le S.ρ0 r0 S.rl S.ρ1
  have l1 : 1 ≤ 1+l := by linarith [S.l0]
  set x := 1+l
  have hρ2 : 1+ρ^2 ≤ 2*x^4 := by
    have : ρ^2 ≤ (x^2)^2 := pow_le_pow_left₀ hx q.2 2
    have : 1 ≤ x^4 := one_le_pow₀ l1
    nlinarith
  have M0 := abs_nonneg (m-1)
  calc 13*M*ρ*(1+ρ^2)*(A^2+|m-1|) ≤ 13*(2*x^4)*(x*r)*(2*x^4)*(A^2+|m-1|) := by gcongr; exact q.1
    _ = 52*x^9*(r*A^2+r*|m-1|) := by ring
    _ ≤ 52*x^9*(r*A^2+48*ε*x) := mul_le_mul_of_nonneg_left (by linarith [S.r_m]) (by positivity)
    _ ≤ 2600*x^10*(r*A^2+ε) := by
        have h9 : x^9 ≤ x^10 := pow_le_pow_right₀ l1 (by norm_num)
        have : 52*x^9*(r*A^2) ≤ 52*x^10*(r*A^2) := by gcongr
        have e : 52*x^9*(48*ε*x) = 2496*x^10*ε := by ring
        have p1 : 0 ≤ x^10*(r*A^2) := by positivity
        have p2 : 0 ≤ x^10*ε := by positivity
        nlinarith

theorem Sizes.cart_low (S : Sizes ε l r A ρ h m) : 13*ρ^2*ρ*(1+ρ^2)*(A^2+|m-1|) + 2*ρ*(4*ε*(2+A+h)) +
    4*ρ*A*(2*(A+2*(4*ε)*h)) ≤ 10000*(1+l)^12*small ε r A := by
  have r0 := S.r0
  have e0 := S.ε0
  have A0 := S.A0
  have h0 := S.h0
  have p0 := S.ρ0
  have q := root_le S.ρ0 r0 S.rl S.ρ1
  have qh := root_le S.h0 r0 S.rl S.h1
  have l1 : 1 ≤ 1+l := by linarith [S.l0]
  have l0 := S.l0
  have t1 := S.even (M := ρ^2) (sq_nonneg _) (by
    have : ρ^2 ≤ ((1+l)^2)^2 := pow_le_pow_left₀ p0 q.2 2
    have : 0 ≤ (1+l)^4 := by positivity
    nlinarith) p0
  set x := 1+l
  have aa : A ≤ 1+A^2 := by nlinarith [sq_nonneg (A-1)]
  have x2 : 1 ≤ x^2 := one_le_pow₀ l1
  have t2 : 2*ρ*(4*ε*(2+A+h)) ≤ 2*x^2*(4*ε*(2*x^2+(1+A^2)*x^2+x^2)) := by
    have : A ≤ (1+A^2)*x^2 := aa.trans (le_mul_of_one_le_right (by positivity) x2)
    gcongr
    · exact q.2
    · linarith
    · exact qh.2
  have t3 : 4*ρ*A*(2*(A+2*(4*ε)*h)) ≤ 8*(x*r)*A^2 + 64*ε*(x^2*(1+A^2)*x^2) := by
    calc 4*ρ*A*(2*(A+2*(4*ε)*h)) = 8*ρ*A^2 + 64*ε*(ρ*A*h) := by ring
      _ ≤ _ := by gcongr; exacts [q.1, q.2, qh.2]
  have h4 := mono_pow l1 (i := 4) (by norm_num)
  have h1 := mono_pow l1 (i := 1) (by norm_num)
  have h10 := mono_pow l1 (i := 10) (by norm_num)
  have e1 : 0 ≤ r*A^2 := by positivity
  have e2 : 0 ≤ ε*A^2 := by positivity
  have u1 := mul_le_mul_of_nonneg_right h10 (by positivity : 0 ≤ r*A^2+ε)
  have u2 := mul_le_mul_of_nonneg_right h4 (by positivity : 0 ≤ ε+ε*A^2)
  have u3 := mul_le_mul_of_nonneg_right h1 e1
  have p1 : 0 ≤ x^12*(r*A^2) := by positivity
  have p2 : 0 ≤ x^12*ε := by positivity
  have p3 : 0 ≤ x^12*(ε*A^2) := by positivity
  unfold small
  have r2 : 2*x^2*(4*ε*(2*x^2+(1+A^2)*x^2+x^2)) = x^4*(32*ε+8*(ε*A^2)) := by ring
  have r3 : 8*(x*r)*A^2 + 64*ε*(x^2*(1+A^2)*x^2) = 8*(x^1*(r*A^2)) + 64*(x^4*(ε+ε*A^2)) := by ring
  have u4 : x^4*(32*ε+8*(ε*A^2)) ≤ 32*(x^4*(ε+ε*A^2)) := by
    have : 0 ≤ x^4*(ε*A^2) := by positivity
    nlinarith
  nlinarith

/-- First order terms. -/
theorem Sizes.cart_up (S : Sizes ε l r A ρ h m) (he : ε ≤ 1) :
    2*ρ*(|m-1| * ρ + A + 4*ε*(2*ρ+A))*(2*ρ) ≤ 10000*(1+l)^12*(small ε r A + rough ε r A) := by
  have r0 := S.r0
  have e0 := S.ε0
  have A0 := S.A0
  have p0 := S.ρ0
  have q := root_le S.ρ0 r0 S.rl S.ρ1
  have l1 : 1 ≤ 1+l := by linarith [S.l0]
  have l0 := S.l0
  have M0 := abs_nonneg (m-1)
  have rm := S.r_m
  have rx : r ≤ 1+l := by linarith [S.rl]
  set x := 1+l
  have aa : A ≤ 1+A^2 := by nlinarith [sq_nonneg (A-1)]
  have q0 : 0 < √ε := Real.sqrt_pos.mpr e0
  have k1 : 4*ρ^2*(|m-1| * ρ) ≤ 192*x^6*ε := by
    calc 4*ρ^2*(|m-1| * ρ) ≤ 4*(x^2)^2*(|m-1| * (x*r)) := by gcongr; exacts [q.2, q.1]
      _ = 4*x^5*(r*|m-1|) := by ring
      _ ≤ 4*x^5*(48*ε*x) := mul_le_mul_of_nonneg_left rm (by positivity)
      _ = _ := by ring
  have k2 : 4*ρ^2*A ≤ 4*(x*(r^2*(√ε + r*A^2/√ε))) := by
    have s1 : A*r ≤ √ε*r+ r*A^2/√ε := by
      rw [← sub_nonneg]
      have : √ε*r + r*A^2/√ε - A*r = r*((√ε-A/2)^2+3/4*A^2)/√ε := by field_simp; ring
      rw [this]; positivity
    have s2 : √ε*r+ r*A^2/√ε ≤ x*(√ε + r*A^2/√ε) := by
      have : 0 ≤ r*A^2/√ε := by positivity
      nlinarith
    calc 4*ρ^2*A ≤ 4*r^3*A := by gcongr; exact S.ρ1
      _ = 4*(r^2*(A*r)) := by ring
      _ ≤ 4*(r^2*(x*(√ε + r*A^2/√ε))) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (s1.trans s2) (by positivity)) (by norm_num)
      _ = _ := by ring
  have k3 : 4*ρ^2*(4*ε*(2*ρ+A)) ≤ 48*x^6*(ε+ε*A^2) := by
    have : 2*ρ+A ≤ 3*x^2*(1+A^2) := by
      have x2 : 1 ≤ x^2 := one_le_pow₀ l1
      have : A ≤ x^2*(1+A^2) := aa.trans (le_mul_of_one_le_left (by positivity) x2)
      have : 0 ≤ x^2*A^2 := by positivity
      nlinarith [q.2]
    calc 4*ρ^2*(4*ε*(2*ρ+A)) ≤ 4*(x^2)^2*(4*ε*(3*x^2*(1+A^2))) := by gcongr; exact q.2
      _ = _ := by ring
  have h6 := mono_pow l1 (i := 6) (by norm_num)
  have h1 := mono_pow l1 (i := 1) (by norm_num)
  have R0 : 0 ≤ rough ε r A := by unfold rough; positivity
  have e1 : 0 ≤ r*A^2 := by positivity
  have e2 : 0 ≤ ε*A^2 := by positivity
  have u1 := mul_le_mul_of_nonneg_right h6 e0.le
  have u2 := mul_le_mul_of_nonneg_right h6 (by positivity : 0 ≤ ε+ε*A^2)
  have u3 := mul_le_mul_of_nonneg_right h1 R0
  rw [pow_one] at u3
  have k2' : 4*ρ^2*A ≤ 4*(x*rough ε r A) := k2
  have p1 : 0 ≤ x^12*(r*A^2) := by positivity
  have p2 : 0 ≤ x^12*ε := by positivity
  have p3 : 0 ≤ x^12*(ε*A^2) := by positivity
  have p4 : 0 ≤ x^12*rough ε r A := by positivity
  have e : 2*ρ*(|m-1| * ρ + A + 4*ε*(2*ρ+A))*(2*ρ) = 4*ρ^2*(|m-1| * ρ) + 4*ρ^2*A + 4*ρ^2*(4*ε*(2*ρ+A)) := by ring
  rw [e]
  unfold small
  nlinarith

end OracleCount.RandomCuts.WindowCuts
