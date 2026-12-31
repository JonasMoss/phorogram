import Mathlib

/-! # The length of a block

`unitLen φ d` is (32φ/(5d²))^(1/3). A block at a place with density φ and slope d has about this length
times n^(-1/3). -/

open Real
noncomputable section
namespace OracleCount.LocalMinimax

/-- The length of a block in units of n^(-1/3). -/
def unitLen (φ d : ℝ) : ℝ := (32/5 * φ / d^2)^(1/3:ℝ)

variable {φ d n l L ε η f0 f1 r : ℝ}

theorem unitLen_pos (hφ : 0 < φ) (hd : d ≠ 0) : 0 < unitLen φ d := by unfold unitLen; positivity

theorem unitLen_cube (hφ : 0 < φ) : unitLen φ d ^ 3 = 32/5 * φ / d^2 := by
  unfold unitLen
  rw [← rpow_natCast, ← rpow_mul (by positivity)]; norm_num

theorem unitLen_sq (hφ : 0 < φ) (hd : d ≠ 0) :
    3.446 * (φ * |d|)^(2/3:ℝ) ≤ d^2 * unitLen φ d ^ 2 := by
  have h0 := unitLen_pos hφ hd
  refine le_of_pow_le_pow_left₀ three_ne_zero (by positivity) ?_
  have e1 : ((φ * |d|)^(2/3:ℝ))^3 = φ^2 * d^2 := by
    rw [← rpow_natCast, ← rpow_mul (by positivity)]; norm_num; rw [mul_pow, sq_abs]
  have e2 : (d^2 * unitLen φ d ^ 2)^3 = (32/5)^2 * (φ^2*d^2) := by
    have : (d^2 * unitLen φ d ^ 2)^3 = d^6 * (unitLen φ d ^ 3)^2 := by ring
    rw [this, unitLen_cube hφ]; field_simp
  rw [mul_pow, e1, e2]
  gcongr; norm_num

/-- The signal in one block is close to 8/5. -/
theorem signal_near (hφ : 0 < φ) (hd : d ≠ 0) (hε : 0 ≤ ε) (hε1 : ε ≤ 1/100) (hn : 0 ≤ n)
    (hL : n * L^3 = 32/5 * φ / d^2) (hL0 : 0 ≤ L) (h1 : (1-ε)*L ≤ l) (h2 : l ≤ L)
    (h3 : |f0 - φ| ≤ ε*φ) (h4 : |f1 - φ| ≤ ε*φ) (h5 : f1 - f0 = r*l) (h6 : |r - d| ≤ ε*|d|) :
    |n * ((√f1 - √f0)^2 * l) - 8/5| ≤ 20*ε := by
  obtain ⟨a1, a2⟩ := abs_le.mp h3
  obtain ⟨b1, b2⟩ := abs_le.mp h4
  have p0 : 0 < f0 := by nlinarith
  have p1 : 0 < f1 := by nlinarith
  have q0 := sqrt_pos.mpr p0
  have q1 := sqrt_pos.mpr p1
  have s0 := sq_sqrt p0.le
  have s1 := sq_sqrt p1.le
  set S := (√f1 + √f0)^2 with hS
  have hl0 : 0 ≤ l := le_trans (mul_nonneg (by linarith) hL0) h1
  -- the sum of the roots
  have hS1 : 4*φ*(1-ε) ≤ S := by
    have m1 : √(φ*(1-ε)) ≤ √f0 := sqrt_le_sqrt (by linarith)
    have m2 : √(φ*(1-ε)) ≤ √f1 := sqrt_le_sqrt (by linarith)
    have m3 := sq_sqrt (show 0 ≤ φ*(1-ε) from mul_nonneg hφ.le (by linarith))
    have m4 := sqrt_nonneg (φ*(1-ε))
    rw [hS]; nlinarith
  have hS2 : S ≤ 4*φ*(1+ε) := by rw [hS]; nlinarith [sq_nonneg (√f1 - √f0)]
  have hSpos : 0 < S := by positivity
  -- the slope
  have hr1 : (1-ε)^2*d^2 ≤ r^2 := by
    have : (1-ε)*|d| ≤ |r| := by
      have := abs_sub_abs_le_abs_sub d r
      rw [abs_sub_comm] at this; linarith
    calc _ = ((1-ε)*|d|)^2 := by rw [mul_pow, sq_abs]
      _ ≤ |r|^2 := pow_le_pow_left₀ (mul_nonneg (by linarith) (abs_nonneg _)) this 2
      _ = _ := sq_abs r
  have hr2 : r^2 ≤ (1+ε)^2*d^2 := by
    have : |r| ≤ (1+ε)*|d| := by linarith [abs_sub_abs_le_abs_sub r d]
    calc _ = |r|^2 := (sq_abs r).symm
      _ ≤ ((1+ε)*|d|)^2 := pow_le_pow_left₀ (abs_nonneg _) this 2
      _ = _ := by rw [mul_pow, sq_abs]
  -- the length
  have hd2 : 0 < d^2 := by positivity
  have hL' : n*L^3*d^2 = 32/5*φ := by rw [hL]; field_simp
  have hl1 : (1-ε)^3*(32/5*φ) ≤ n*l^3*d^2 := by
    have : ((1-ε)*L)^3 ≤ l^3 := pow_le_pow_left₀ (mul_nonneg (by linarith) hL0) h1 3
    rw [← hL']
    have := mul_le_mul_of_nonneg_left this (mul_nonneg hn hd2.le)
    linarith
  have hl2 : n*l^3*d^2 ≤ 32/5*φ := by
    have : l^3 ≤ L^3 := pow_le_pow_left₀ hl0 h2 3
    rw [← hL']
    have := mul_le_mul_of_nonneg_left this (mul_nonneg hn hd2.le)
    linarith
  set Y := n * ((√f1 - √f0)^2 * l) with hY
  have e : Y*S = n*l^3*r^2 := by
    have : (√f1 - √f0)^2 * (√f1 + √f0)^2 = (r*l)^2 := by rw [← h5, ← mul_pow, ← s0, ← s1]; simp only [sqrt_sq q0.le, sqrt_sq q1.le]; ring
    calc Y*S = n*l*((√f1 - √f0)^2 * (√f1 + √f0)^2) := by rw [hY, hS]; ring
      _ = _ := by rw [this]; ring
  have hnl : 0 ≤ n*l^3 := by positivity
  have u1 : Y*S ≤ (1+ε)^2*(32/5*φ) := by
    rw [e]; nlinarith [mul_le_mul_of_nonneg_left hr2 hnl, mul_le_mul_of_nonneg_left hl2 (sq_nonneg (1+ε))]
  have u2 : (1-ε)^5*(32/5*φ) ≤ Y*S := by
    rw [e]
    have := mul_le_mul_of_nonneg_left hl1 (sq_nonneg (1-ε))
    nlinarith [mul_le_mul_of_nonneg_left hr1 hnl]
  have hY0 : 0 ≤ Y := by positivity
  have v1 : Y*(1-ε) ≤ (1+ε)^2*(8/5) := by
    have := mul_le_mul_of_nonneg_left hS1 hY0
    have h : φ*(Y*(1-ε)) ≤ φ*((1+ε)^2*(8/5)) := by linarith
    exact le_of_mul_le_mul_left h hφ
  have v2 : (1-ε)^5*(8/5) ≤ Y*(1+ε) := by
    have := mul_le_mul_of_nonneg_left hS2 hY0
    have h : φ*((1-ε)^5*(8/5)) ≤ φ*(Y*(1+ε)) := by linarith
    exact le_of_mul_le_mul_left h hφ
  have v3 : 1 - 5*ε ≤ (1-ε)^5 := by
    have := one_add_mul_le_pow (a := -ε) (by linarith) 5
    norm_num at this ⊢; linarith
  rw [abs_le]
  constructor
  · by_contra h; push Not at h; nlinarith
  · by_contra h; push Not at h; nlinarith

/-- The rise in one block, seen from the loss. -/
theorem rise_low (hε : 0 ≤ ε) (hε1 : ε ≤ 1/100) (hL0 : 0 ≤ L) (h1 : (1-ε)*L ≤ l) (h6 : |r - d| ≤ ε*|d|) :
    (1-4*ε)*(d^2*L^2) ≤ (r*l)^2 := by
  have : (1-ε)*|d| ≤ |r| := by
    have := abs_sub_abs_le_abs_sub d r
    rw [abs_sub_comm] at this; linarith
  have h7 : ((1-ε)*|d|)*((1-ε)*L) ≤ |r| * l :=
    mul_le_mul this h1 (mul_nonneg (by linarith) hL0) (abs_nonneg _)
  have h8 := pow_le_pow_left₀ (mul_nonneg (mul_nonneg (by linarith) (abs_nonneg _))
    (mul_nonneg (by linarith) hL0)) h7 2
  have e1 : (|r| * l)^2 = (r*l)^2 := by rw [mul_pow, sq_abs, mul_pow]
  have e2 : (((1-ε)*|d|)*((1-ε)*L))^2 = (1-ε)^4*(d^2*L^2) := by
    rw [mul_pow, mul_pow, sq_abs]; ring
  have v3 : 1 - 4*ε ≤ (1-ε)^4 := by
    have := one_add_mul_le_pow (a := -ε) (by linarith) 4
    norm_num at this ⊢; linarith
  rw [← e1]; refine le_trans ?_ h8
  rw [e2]; gcongr

end OracleCount.LocalMinimax
