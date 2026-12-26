module
public import RegularSecond.Continuous.Drift

/-! # Bounds on the deterministic error before choosing a window -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Continuous
open LineSpline
open Spline (wav saw)
variable {U : Set ℝ} {f v e w g d : ℝ → ℝ} {C c δ h a T : ℝ} {n : ℕ}

open Spline (Ord ord_small)
variable (D : LineSpline.Dens U f v C)
include D

theorem rest_ord : ∃ K, ∀ {n : ℕ} {h x : ℝ}, Nums v c n →
    Ord n h 1 (-(1 / 3 - 1 / 100)) → Ord n x 1 (-(1 / 8) + 1 / 200) →
    Ord n (rest (∫ x, v x ^ 2) C (gap4 c n) h x) K (-(19 / 100)) := by
  have hC := D.mod.pos
  refine ⟨?_, fun {n h x} O hm hx => ?_⟩
  rotate_left
  · have hn1 : (1:ℝ) ≤ n := by exact_mod_cast O.one
    have hn : (0:ℝ) < n := by linarith
    have k (r : ℝ) (hr : 0 ≤ r) : Ord n r r 0 := Ord.const hr
    have a1 := (((k (2 * C) (by positivity)).mul hn O.d).sqrt hn)
    have a2 := ((hm.mul hn O.di).mul hn (k √(∫ x, v x ^ 2) (sqrt_nonneg _)))
    have a3 := (((k (2 * C) (by positivity)).mul hn hm).sqrt hn)
    simp only [rest, div_eq_mul_inv h]
    exact ((a1.add hn1 a2 (c := -(7 / 100)) (by norm_num) (by norm_num)).mul hn hx).add hn1
      ((k 2 (by norm_num)).mul hn (a3.mul hn ((k 2 (by norm_num)).mul hn
        (hx.add hn1 a1 (c := -(12 / 100)) (by norm_num) (by norm_num))))) (c := -(19 / 100))
      (by norm_num) (by norm_num)

theorem wave_ord (k : ℝ) {p : ℝ} (hp' : p ≤ 1 / 3) :
    ∃ K, ∀ {n : ℕ} {h a : ℝ}, Nums v c n → 0 < h → h ≤ gap4 c n → Aligned U a →
      Ord n h k (-p) → Ord n |wave v (gap4 c n) (1 / h) (a / h)| K (-(p / 2)) := by
  have hC := D.mod.pos
  refine ⟨2 * √(2 * C * k) * √(∫ x, v x ^ 2) + C * c, fun {n h a} O hh hfit ha hmi => ?_⟩
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast O.one
  have hn : (0:ℝ) < n := by linarith
  have k (r : ℝ) (hr : 0 ≤ r) : Ord n r r 0 := Ord.const hr
  have h1 := wave_uniform D.mod D.dom O.pos O.le hh ha hfit
  have a1 := ((k 2 (by norm_num)).mul hn (((k (2 * C) (by positivity)).mul hn hmi).sqrt hn)).mul hn
    (k √(∫ x, v x ^ 2) (sqrt_nonneg _))
  have a2 := (k C hC).mul hn O.d
  have := a1.add hn1 a2 (c := -(p / 2)) (by linarith) (by linarith)
  exact ⟨abs_nonneg _, h1.trans this.2⟩

/-- Bound the error in terms of the width and the wave coefficient. -/
theorem exc_ord {k q p W w : ℝ} (hq : q ≤ 1/3)
    (hp : p ≤ 19/100 + 2*q) (hp' : p ≤ w + 2*q) (c : ℝ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ {n : ℕ} {g d : ℝ → ℝ} {h a : ℝ}, Nums v c n →
      Err U (gap4 c n) f v g d → nrm d ≤ (n:ℝ)^(-(1/8) + 1/200 : ℝ) →
      0 < h → h ≤ 1 → Aligned U a → Ord n h 1 (-(1/3-1/100)) →
      Ord n h k (-q) → Ord n |wave v (gap4 c n) (1/h) (a/h)| W (-w) → ∀ r : ℝ,
      |exc f v d c (fun x => g x - f x) n h a r| ≤
        L * (n:ℝ)^(-p) + L * (n:ℝ)^(-(12/100)-2*q-1/3) * |1/h-lineCount v n| + 2 * |r| := by
  obtain ⟨Kr, hr⟩ := rest_ord (c := c) D
  obtain ⟨Ks, hs⟩ := sg_ord (c := c) D
  let α := ((slopeEnergy (LineSpline.pr v) / 6) ^ (1/3:ℝ))⁻¹
  let L₁ := 2 * (Kr * k ^ 2) + 2 * (W * k ^ 2)
  let L₂ := Ks * (k * α ^ 2 + k ^ 2 * α)
  let L := |L₁| + |L₂|
  refine ⟨L, by unfold L; positivity, fun {n g d h a} O E hd hh hle ha h₀ h₁ h₂ r => ?_⟩
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast O.one
  have hn : (0:ℝ) < n := by linarith
  have hdo : Ord n (nrm d) 1 (-(1/8)+1/200) := ⟨sqrt_nonneg _, by rwa [one_mul]⟩
  have two : Ord (n:ℝ) 2 2 0 := Ord.const (by norm_num)
  have b1 := two.mul hn ((hr O h₀ hdo).mul hn (h₁.pow hn 2))
  have b2 := two.mul hn (h₂.mul hn (h₁.pow hn 2))
  have b3 := (hs O hdo).mul hn ((h₁.mul hn (O.Mi.pow hn 2)).add hn1
    ((h₁.pow hn 2).mul hn O.Mi) (c := -2*q-1/3)
    (by push_cast; linarith) (by push_cast; linarith))
  have b4 := b1.add hn1 b2 (c := -p) (by push_cast; linarith) (by push_cast; linarith)
  have hM := O.Mpos
  rw [pr_count] at hM
  refine (exc_le D E O.pos O.le hh hle ha hM r).trans (add_le_add (add_le_add ?_ ?_) le_rfl)
  · refine b4.2.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    exact (le_abs_self L₁).trans (le_add_of_nonneg_right (abs_nonneg L₂))
  · rw [mul_left_comm, mul_comm |1 / h - lineCount v n|]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    rw [pr_count, show (-(12/100) + (-2*q-1/3) : ℝ) = -(12/100)-2*q-1/3 by ring] at b3
    refine b3.2.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    exact (le_abs_self L₂).trans (le_add_of_nonneg_left (abs_nonneg L₁))

end OracleCount.RegularSecond.Continuous
