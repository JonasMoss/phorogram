import Mathlib.Tactic

/-! # Inequalities in natural units

Units: x is the number of bins and y the number of long bins, both divided by the best number of
bins; losses are divided by the best squared bias. A partition has squared bias B ≥ 1/y², squared
error N ≤ 2 min(x-y, x/2) and score R = B - N, all up to an error e. The loss is B + N.
`select_small` bounds the loss of the selected fit, `hindsight_small` the loss of every fit. -/

noncomputable section
namespace OracleCount.ShortBins

variable {x y R N B C e θ t s : ℝ}

theorem tangent (hy : 0 < y) {u : ℝ} (hu : 0 < u) : 3*u^2 - 2*u^3*y ≤ 1/y^2 := by
  rw [le_div_iff₀ (by positivity)]
  nlinarith [mul_nonneg (sq_nonneg (1-u*y)) (show 0 ≤ 1+2*u*y by positivity)]

/-- The excess at y. -/
def hh (y : ℝ) : ℝ := 1/y^2 + 2*y - 3

theorem hh_nonneg (hy : 0 < y) : 0 ≤ hh y := by
  have := tangent hy one_pos; unfold hh; linarith

theorem dist_le (hy : 0 < y) (hθ : 0 < θ) (hθ1 : θ ≤ 1/4) : |y-1| ≤ θ + hh y/(4*θ) := by
  have h0 := hh_nonneg hy
  rcases le_total y 2 with h | h
  · have h1 : (y-1)^2 ≤ hh y := by
      have e : hh y = (y-1)^2*((1+2*y)/y^2) := by unfold hh; field_simp; ring
      rw [e]
      have : 1 ≤ (1+2*y)/y^2 := by rw [le_div_iff₀ (by positivity)]; nlinarith
      exact le_mul_of_one_le_right (sq_nonneg _) this
    have h2 : |y-1| ≤ θ + (y-1)^2/(4*θ) := by
      have e : θ + (y-1)^2/(4*θ) = (4*θ^2+(y-1)^2)/(4*θ) := by field_simp
      rw [e, le_div_iff₀ (by positivity), ← sq_abs (y-1)]
      nlinarith [sq_nonneg (|y-1|-2*θ)]
    refine h2.trans ?_
    gcongr
  · have h1 : y - 1 ≤ hh y := by
      have : 0 ≤ 1/y^2 := by positivity
      unfold hh; linarith
    have h2 : hh y ≤ hh y/(4*θ) := by
      rw [le_div_iff₀ (by positivity)]; nlinarith
    rw [abs_of_nonneg (by linarith)]; linarith

/-- What is known of a partition. -/
structure Fact (x y R N B C e : ℝ) : Prop where
  y_pos : 0 < y
  e_nonneg : 0 ≤ e
  score : R = B - N - C
  cross : |C| ≤ e
  noise : N ≤ 2*min (x-y) (x/2) + e
  noise_nonneg : 0 ≤ N
  bias : 1/y^2 - e ≤ B

theorem Fact.excess (h : Fact x y R N B C e) : hh y ≤ R - (3-2*x) + 3*e := by
  have h1 := h.noise
  have h2 := min_le_left (x-y) (x/2)
  have h3 := (abs_le.mp h.cross).2
  have h4 := h.bias
  have h5 := h.score
  unfold hh; linarith

theorem Fact.noise_le (h : Fact x y R N B C e) : N ≤ 2*(x-1) + 2*|y-1| + e := by
  have h1 := h.noise
  have h2 := min_le_left (x-y) (x/2)
  have := neg_abs_le (y-1)
  linarith

theorem Fact.noise_ge (h : Fact x y R N B C e) : 1/y^2 - R - 2*e ≤ N := by
  have h3 := (abs_le.mp h.cross).2
  have h4 := h.bias
  have h5 := h.score
  linarith

/-- The score is low only if y is close to one; so the squared error is large. -/
theorem Fact.noise_low (h : Fact x y R N B C e) (hθ : 0 < θ) (hθ1 : θ ≤ 1/4) :
    2*(x-1) - 2*θ - (1+1/(2*θ))*(R - (3-2*x) + 3*e) ≤ N := by
  have h1 := h.excess
  have h2 := h.noise_ge
  have h3 := dist_le h.y_pos hθ hθ1
  have h4 := tangent h.y_pos one_pos
  have h5 := le_abs_self (y-1)
  have h6 : hh y/(4*θ) ≤ (R - (3-2*x) + 3*e)/(4*θ) := by gcongr
  have h7 := h.e_nonneg
  have e1 : (1+1/(2*θ))*(R - (3-2*x) + 3*e) =
      (R - (3-2*x) + 3*e) + 2*((R - (3-2*x) + 3*e)/(4*θ)) := by field_simp; ring
  rw [e1]; linarith

theorem four_le (hx : 2 ≤ x) (hy : 0 < y) : 4/x^2 ≤ 1/y^2 + max (2*y-x) 0 := by
  have hx0 : 0 < x := by linarith
  have h1 := tangent hy (show 0 < 2/x by positivity)
  have e1 : 3*(2/x)^2 = 12/x^2 := by ring
  have e2 : 2*(2/x)^3*y = 16*y/x^3 := by ring
  rw [e1, e2] at h1
  rcases le_total (2*y) x with h | h
  · have h2 : 16*y/x^3 ≤ 8/x^2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [pow_pos hx0 2]
    have h3 : 12/x^2 = 4/x^2+8/x^2 := by ring
    linarith [le_max_right (2*y-x) 0]
  · have h2 : 16*y/x^3 - 8/x^2 ≤ 2*y-x := by
      have e3 : 16*y/x^3 - 8/x^2 = 8/x^3*(2*y-x) := by field_simp; ring
      rw [e3]
      refine mul_le_of_le_one_left (by linarith) ?_
      rw [div_le_one (by positivity)]
      have := pow_le_pow_left₀ (by norm_num) hx 3
      linarith
    have h3 : 12/x^2 = 4/x^2+8/x^2 := by ring
    linarith [le_max_left (2*y-x) 0]

theorem Fact.score_ge (h : Fact x y R N B C e) : 1/y^2 + max (2*y-x) 0 - x - 3*e ≤ R := by
  have h1 := h.noise
  have h3 := (abs_le.mp h.cross).2
  have h4 := h.bias
  have h5 := h.score
  have h6 : 2*min (x-y) (x/2) = x - max (2*y-x) 0 := by
    rcases le_total (2*y) x with h | h
    · rw [min_eq_right (by linarith), max_eq_right (by linarith)]; ring
    · rw [min_eq_left (by linarith), max_eq_left (by linarith)]; ring
  linarith

/-- With at least twice the best number of bins. -/
theorem Fact.noise_big (h : Fact x y R N B C e) (hx : 2 ≤ x) :
    x - 4/x^2 + (if x ≤ 3 then 1/4 else 0) - 2*(R + x - 4/x^2 + 3*e) ≤ N := by
  have h1 := h.noise_ge
  have h2 := h.score_ge
  have h3 := four_le hx h.y_pos
  have h4 := h.e_nonneg
  have hy : 0 ≤ 1/y^2 := by have := h.y_pos; positivity
  split_ifs with h5
  · have h6 : 4/x^2 ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
    have h7 := tangent h.y_pos (show (0:ℝ) < 1/2 by norm_num)
    norm_num at h7
    have h8 := le_max_left (2*y-x) 0
    have h9 : 1/y^2 = (y^2)⁻¹ := one_div _
    linarith
  · linarith

/-- **The selected fit, for numbers of bins of the order of the best one.** Here m is the mean of
the squared error. -/
theorem select_small {m : ℝ} (h : Fact x y R N B C e) (hθ : 0 < θ) (hθ1 : θ ≤ 1/4) (ht : 0 ≤ t)
    (hs : 0 ≤ s) (hm : 0 ≤ m) (hsel : R + 2*m ≤ 1 + t)
    (h1 : 1 ≤ x → x < 2 → 4*(x-1) - s ≤ 2*m)
    (h2 : 2 ≤ x → 2*(x - 4/x^2 + (if x ≤ 3 then 1/4 else 0)) - s ≤ 2*m) :
    R + 2*N ≤ 1 + 4*θ + (20+1/θ)*(t+s+3*e) ∧ (x ≤ 2 ∨ x ≤ 8*(t+s+3*e)) := by
  have he := h.e_nonneg
  have hD : 0 ≤ t+s+3*e := by positivity
  have key (hx : hh y ≤ t+s+3*e - 2*|x-1|) (hR : R ≤ 1+t+s-4*max (x-1) 0) :
      R + 2*N ≤ 1 + 4*θ + (20+1/θ)*(t+s+3*e) := by
    have k1 := h.noise_le
    have k2 := dist_le h.y_pos hθ hθ1
    have k3 : hh y/(4*θ) ≤ (t+s+3*e)/(4*θ) := by
      have := abs_nonneg (x-1)
      gcongr; linarith
    have k4 := le_max_left (x-1) 0
    have e1 : (20+1/θ)*(t+s+3*e) = 20*(t+s+3*e) + 4*((t+s+3*e)/(4*θ)) := by field_simp
    rw [e1]; linarith
  have h3 := h.excess
  rcases le_total x 1 with hx | hx
  · refine ⟨key ?_ ?_, .inl (by linarith)⟩
    · rw [abs_of_nonpos (by linarith)]; linarith
    · rw [max_eq_right (by linarith)]; linarith
  rcases lt_or_ge x 2 with hx2 | hx2
  · have h4 := h1 hx hx2
    refine ⟨key ?_ ?_, .inl hx2.le⟩
    · rw [abs_of_nonneg (by linarith)]; linarith
    · rw [max_eq_left (by linarith)]; linarith
  · have h4 := h2 hx2
    have h5 := h.score_ge
    have h6 := four_le hx2 h.y_pos
    have hx0 : 0 < x := by linarith
    have h7 : 1 + x/8 ≤ x - 4/x^2 + 2*(if x ≤ 3 then 1/4 else 0) := by
      have h8 : 4/x^2 ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
      split_ifs with h9
      · have : 4/x^2 ≤ 2 - x/2 + (x-2)^2 := by
          rw [div_le_iff₀ (by positivity)]
          nlinarith [mul_nonneg (sub_nonneg.mpr hx2) (sub_nonneg.mpr h9), sq_nonneg (x-2), pow_pos hx0 2,
            mul_nonneg (sq_nonneg (x-2)) (sq_nonneg x)]
        nlinarith
      · push Not at h9
        linarith
    have h8 : x ≤ 8*(t+s+3*e) := by linarith
    refine ⟨?_, .inr h8⟩
    have h9 := h.noise
    have h10 := min_le_right (x-y) (x/2)
    have : 0 ≤ 1/θ*(t+s+3*e) := by positivity
    linarith

/-- **Every fit, with fewer bins than twice the best number.** -/
theorem hindsight_small (h : Fact x y R N B C e) (hθ : 0 < θ) (hθ1 : θ ≤ 1/4) (ht : 0 ≤ t)
    (h1 : 1 ≤ x → R ≤ 3 - 2*x + t) : 1 - 4*θ - (4+1/θ)*(t+3*e) ≤ B + N := by
  have he := h.e_nonneg
  have h2 := tangent h.y_pos one_pos
  have h3 := h.bias
  have hq : 0 ≤ 1/θ*(t+3*e) := by positivity
  rcases le_total x 1 with hx | hx
  · have h4 := h.noise
    have h5 := min_le_left (x-y) (x/2)
    have h6 := h.noise_nonneg
    linarith
  · have h4 := h1 hx
    have h5 := h.excess
    have h6 := h.noise_ge
    have h7 := dist_le h.y_pos hθ hθ1
    have h8 := le_abs_self (y-1)
    have h9 : hh y/(4*θ) ≤ (t+3*e)/(4*θ) := by gcongr; linarith
    have e1 : (4+1/θ)*(t+3*e) = 4*(t+3*e) + 4*((t+3*e)/(4*θ)) := by field_simp
    rw [e1]; linarith

end OracleCount.ShortBins
