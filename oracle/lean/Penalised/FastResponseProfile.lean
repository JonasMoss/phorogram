module
public import Penalised.FastResponseSecant
import Mathlib.Tactic

/-! Scalar optimisation with a monotone correction. All pressure and
risk approximations are inputs to these deterministic comparisons. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.LongResponse

/-- Unit increments control the whole forward window, including jumps. -/
theorem unit_control {j : ℝ → ℝ} (hj : Monotone j) {x y ε : ℝ}
    (hxy : x ≤ y) (he : 0 ≤ ε)
    (h : ∀ z ∈ Set.Icc x y, j (z + 1) - j z ≤ ε) :
    j y - j x ≤ (1 + (y-x)) * ε := by
  have step (m : ℕ) (hm : (m : ℝ) ≤ y-x) :
      j (x + m) - j x ≤ m * ε := by
    induction m with
    | zero => simp
    | succ m ih =>
      push_cast at hm ⊢
      rw [← add_assoc]
      linarith [ih (by linarith), h (x + m) ⟨by simp, by linarith⟩]
  let m := ⌊y-x⌋₊
  have hm : (m : ℝ) ≤ y-x := Nat.floor_le (sub_nonneg.mpr hxy)
  have ht : y-x < (m : ℝ) + 1 := Nat.lt_floor_add_one _
  have h₁ := h (x+m) ⟨by simp, by linarith⟩
  have h₂ := hj (show y ≤ x + m + 1 by linarith)
  linarith [step m hm, mul_le_mul_of_nonneg_right hm he]

/-- If there is a unit jump of total mass η, some cell of a k-way
subdivision has at least its share. No continuity is needed. -/
theorem find_jump {j : ℝ → ℝ} {p η : ℝ} (k : ℕ) (hk : 0 < k)
    (h : η ≤ j (p+1) - j p) :
    ∃ a ∈ Set.Icc p (p+1), a + 1/k ≤ p+1 ∧ η/k ≤ j (a + 1/k) - j a := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  by_contra! hn
  let f (i : ℕ) := j (p + i / (k : ℝ))
  have hs : ∑ i ∈ Finset.range k, (f (i+1) - f i) <
      ∑ _i ∈ Finset.range k, η / (k : ℝ) := by
    apply Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr hk.ne')
    intro i hi
    have hil : (i : ℝ) + 1 ≤ k := by exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hi)
    have hz : (i : ℝ)/k + 1/k ≤ 1 := by
      rw [← add_div, div_le_iff₀ hk']
      simpa using hil
    have hb : p + (i : ℝ)/k + 1/k ≤ p+1 := by linarith
    have hr := hn (p + (i : ℝ)/k) ⟨by simp; positivity, by linarith [show 0 < 1/(k:ℝ) by positivity]⟩ hb
    simpa [f, add_div, add_assoc] using hr
  rw [Finset.sum_range_sub, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hs
  simp [f, hk'.ne'] at hs
  rw [mul_div_cancel₀ _ hk'.ne'] at hs
  exact (not_lt.mpr h) hs

/-- The common risk baseline drops out. The right-shifted slope in the
lower bound and left-shifted slope in the upper bound straddle a jump. -/
theorem jump_regret {j : ℝ → ℝ} (hj : Monotone j)
    {x a y h c η r₀ r₁ b g₀ g₁ e : ℝ}
    (hc : 0 ≤ c) (hx : x ≤ a) (hy : a + h ≤ y)
    (jump : η ≤ j (a+h) - j a)
    (lo : g₀ - c*j x - e ≤ r₀ - b)
    (hi : r₁ - b ≤ g₁ - c*j y + e) :
    c*η - (g₁ - g₀) - 2*e ≤ r₀ - r₁ := by
  have hm : η ≤ j y - j x := by linarith [hj hx, hj hy]
  linarith [mul_le_mul_of_nonneg_left hm hc]

/-- A minimiser of the scalar profile shifted by δ competes with any
admissible offset s for which s+δ belongs to the comparison interval. -/
theorem shifted_minimum {R G : ℝ → ℝ} {I : Set ℝ} {m s δ e B : ℝ}
    (hm : ∀ t ∈ I, G m ≤ G t) (hs : s + δ ∈ I)
    (lower : G (s + δ) - e ≤ R s - B)
    (upper : R (m + δ) - B ≤ G m + e) :
    R (m + δ) ≤ R s + 2*e := by
  linarith [hm _ hs]

/-- At the proposed offset, moving right by h incurs at most a
quadratic increase in the smooth component of risk. -/
theorem smooth_cost {A b t h : ℝ} (hb : 0 ≤ b) (hh : 0 ≤ h)
    (hopt : A * Real.exp (-t / 2) = 2*b) :
    b*(t+h) + A * Real.exp (-(t+h)/2) - (b*t + A * Real.exp (-t/2)) ≤ b*h^2/2 := by
  have hu := Real.add_one_le_exp (h/2)
  have hv : Real.exp (-h/2) ≤ 1 / (1 + h/2) := by
    rw [neg_div, Real.exp_neg, one_div]
    exact inv_anti₀ (by positivity) (by linarith)
  have hw : 1 / (1+h/2) ≤ 1 - h/2 + h^2/4 := by
    rw [div_le_iff₀ (by positivity : (0:ℝ) < 1+h/2)]
    nlinarith [show 0 ≤ h^3 by positivity]
  rw [show -(t+h)/2 = -t/2 + -h/2 by ring, Real.exp_add, ← mul_assoc, hopt]
  linarith [mul_le_mul_of_nonneg_left (hv.trans hw) hb]

/-- A moved cut cannot lie below the line of mean adjacent height. -/
theorem cut_support {l r dx dy : ℝ} (hlr : l < r)
    (h : 2 * (l-r) * (dy - (l+r)*dx/2) ≤ 0) :
    (l+r)*dx/2 ≤ dy := by
  by_contra! hf
  exact (not_lt.mpr h) (mul_pos_of_neg_of_neg (by linarith) (by linarith))

/-- Uncrossing two strictly nested edges gains squared score after
subtracting the slope of the inner edge. -/
theorem uncross_gain {x y z A B : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (ha : 0 < A) (hb : 0 < B) :
    (z*B - x*A)^2 / (x+y+z) <
      x^2*A^2/(x+y) + z^2*B^2/(y+z) := by
  have h : (z*B - x*A)^2 < x^2*A^2 + z^2*B^2 := by
    linarith [show 0 < x*A*(z*B) by positivity]
  refine (div_lt_div_of_pos_right h (by positivity : 0 < x+y+z)).trans_le ?_
  rw [add_div]
  exact add_le_add (div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith))
    (div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith))

/-- Dilation residual expressed using the active count. -/
theorem count_residual {N B Q p F τ : ℝ}
    (h : F = B + N + τ*p + τ^2*Q) :
    N - (2/3*F - τ*p/2) = -(2*B-N+τ*p/2+2*τ^2*Q)/3 := by
  rw [h]
  ring

end OracleCount.Penalised.Extreme.Fast.LongResponse
