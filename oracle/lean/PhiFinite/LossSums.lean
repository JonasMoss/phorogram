module

public import PhiFinite.OneSide
import Mathlib.Tactic

/-! # Tools for the second moment of the loss

`stay_any` is `stay_side` for every drift and every number of steps. `sum_two` and `sum_drift` are
the two sums over the place of the maximum in the proof of (4.4) in
`oracle/notes/phi-law-finite.md`. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.PhiFinite
open SharpRisk MeshExcess

/-- (4.3) without a condition on the drift. -/
theorem stay_any : ∃ K : ℝ, 1 ≤ K ∧ ∀ (J : ℕ) (μ y : ℝ), 0 ≤ y →
    gaussLaw.real (Up μ y J) ≤ K*(1+y)*(|μ| + 1/√((J:ℝ)+1)) := by
  obtain ⟨K, hK, h⟩ := stay_side
  refine ⟨2*K+2, by linarith, fun J μ y hy => ?_⟩
  have hJ1 : 0 < √((J:ℝ)+1) := Real.sqrt_pos.mpr (by positivity)
  have h0 : 0 ≤ 1/√((J:ℝ)+1) := by positivity
  have hμ := abs_nonneg μ
  have hKy : 0 ≤ K*(1+y) := by positivity
  -- a probability is at most 1
  have big (h1 : 1 ≤ 2*(|μ| + 1/√((J:ℝ)+1))) :
      gaussLaw.real (Up μ y J) ≤ (2*K+2)*(1+y)*(|μ| + 1/√((J:ℝ)+1)) := by
    refine measureReal_le_one.trans ?_
    have h2 : 2 ≤ (2*K+2)*(1+y) := by nlinarith
    nlinarith
  rcases Nat.eq_zero_or_pos J with rfl | hJ
  · refine big ?_
    simp only [Nat.cast_zero, zero_add, Real.sqrt_one, div_one]; linarith
  · rcases le_or_gt 1 |μ| with h1 | h1
    · exact big (by linarith)
    · -- the number of steps for `stay_side`
      obtain ⟨J', h2, h3, h4, h5⟩ : ∃ J', 1 ≤ J' ∧ J' ≤ J ∧ |μ| * √J' ≤ 1 ∧
          1/√(J':ℝ) ≤ 2*(|μ| + 1/√((J:ℝ)+1)) := by
        have hJr : (1:ℝ) ≤ J := by exact_mod_cast hJ
        rcases le_or_gt (|μ| * √J) 1 with h2 | h2
        · refine ⟨J, hJ, le_rfl, h2, ?_⟩
          have h3 : √((J:ℝ)+1) ≤ 2*√J := by
            refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
            rw [mul_pow, Real.sq_sqrt (by linarith)]; linarith
          have h4 : 1/√(J:ℝ) ≤ 2*(1/√((J:ℝ)+1)) := by
            rw [mul_one_div, div_le_div_iff₀ (by positivity) hJ1]; linarith
          linarith
        · have hμ0 : 0 < |μ| := by
            by_contra! h3
            rw [le_antisymm h3 hμ, zero_mul] at h2; linarith
          have hμ2 : 0 < |μ|^2 := by positivity
          have h3 : 1 ≤ 1/|μ|^2 := by
            rw [le_div_iff₀ hμ2, one_mul]; nlinarith
          have h4 : (⌊1/|μ|^2⌋₊ : ℝ) ≤ 1/|μ|^2 := Nat.floor_le (by positivity)
          have h5 : 1 ≤ ⌊1/|μ|^2⌋₊ := (Nat.one_le_floor_iff _).mpr h3
          have h5' : (1:ℝ) ≤ (⌊1/|μ|^2⌋₊ : ℝ) := by exact_mod_cast h5
          have h6 : 1/|μ|^2 ≤ 2*(⌊1/|μ|^2⌋₊ : ℝ) := by
            linarith [(Nat.lt_floor_add_one (1/|μ|^2)).le]
          refine ⟨⌊1/|μ|^2⌋₊, h5, ?_, ?_, ?_⟩
          · refine Nat.floor_le_of_le ?_
            rw [div_le_iff₀ hμ2]
            have := mul_self_le_mul_self zero_le_one h2.le
            have h7 := Real.mul_self_sqrt (zero_le_one.trans hJr)
            nlinarith
          · rw [← le_div_iff₀' hμ0]
            refine Real.sqrt_le_iff.mpr ⟨by positivity, h4.trans_eq ?_⟩
            rw [div_pow, one_pow]
          · have h7 : 1/√(⌊1/|μ|^2⌋₊ : ℝ) ≤ 2*|μ| := by
              rw [div_le_iff₀ (Real.sqrt_pos.mpr (by linarith)), ← div_le_iff₀' (by positivity)]
              refine Real.le_sqrt_of_sq_le ?_
              rw [div_pow, one_pow, mul_pow]
              refine le_trans ?_ (show 1/|μ|^2/2 ≤ (⌊1/|μ|^2⌋₊ : ℝ) by linarith)
              rw [div_div]
              exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
            linarith
      have h6 := (measureReal_mono (Up_mono (μ := μ) le_rfl h3)).trans (h J' μ y h2 h4 hy)
      refine h6.trans ?_
      have h7 : K*(1+y)/√(J':ℝ) = K*(1+y)*(1/√(J':ℝ)) := by ring
      rw [h7]
      refine (mul_le_mul_of_nonneg_left h5 hKy).trans ?_
      nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ 1+y) (add_nonneg hμ h0)]

theorem sum_root (n : ℕ) : ∑ k ∈ Finset.range n, 1/√((k:ℝ)+1) ≤ 2*√n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have h1 : 0 < √((n:ℝ)+1) := Real.sqrt_pos.mpr (by positivity)
    have h2 := Real.mul_self_sqrt (by positivity : (0:ℝ) ≤ (n:ℝ)+1)
    have h3 := Real.mul_self_sqrt (by positivity : (0:ℝ) ≤ (n:ℝ))
    have h4 : 1/√((n:ℝ)+1) ≤ 2*(√((n:ℝ)+1) - √n) := by
      rw [div_le_iff₀ h1]; nlinarith [sq_nonneg (√((n:ℝ)+1) - √n)]
    push_cast
    linarith

/-- The places of the maximum without a drift. -/
theorem sum_two (n : ℕ) :
    ∑ k ∈ Finset.range n, 1/√((k:ℝ)+1) * (1/√(((n-1-k : ℕ):ℝ)+1)) ≤ 4 := by
  have hn : 0 < √((n:ℝ)+1) := Real.sqrt_pos.mpr (by positivity)
  have h1 : ∀ k ∈ Finset.range n, 1/√((k:ℝ)+1) * (1/√(((n-1-k : ℕ):ℝ)+1)) ≤
      1/√((n:ℝ)+1) * (1/√((k:ℝ)+1) + 1/√(((n-1-k : ℕ):ℝ)+1)) := by
    intro k hk
    have hk' := Finset.mem_range.mp hk
    have e : (k:ℝ)+1 + (((n-1-k : ℕ):ℝ)+1) = n+1 := by
      have : k+1+((n-1-k)+1) = n+1 := by omega
      exact_mod_cast this
    set a := √((k:ℝ)+1) with ha
    set b := √(((n-1-k : ℕ):ℝ)+1) with hb
    have ha0 : 0 < a := Real.sqrt_pos.mpr (by positivity)
    have hb0 : 0 < b := Real.sqrt_pos.mpr (by positivity)
    have h2 : √((n:ℝ)+1) ≤ a+b := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      have h3 := Real.mul_self_sqrt (by positivity : (0:ℝ) ≤ (k:ℝ)+1)
      have h4 := Real.mul_self_sqrt (by positivity : (0:ℝ) ≤ ((n-1-k : ℕ):ℝ)+1)
      nlinarith [mul_pos ha0 hb0]
    have h3 : 1/a*(1/b) = 1/(a+b)*(1/a+1/b) := by field_simp; ring
    rw [h3]
    exact mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le hn h2) (by positivity)
  refine (Finset.sum_le_sum h1).trans ?_
  have h2 := Finset.sum_range_reflect (fun k => 1/√((k:ℝ)+1)) n
  rw [← Finset.mul_sum, Finset.sum_add_distrib, h2, one_div_mul_eq_div, div_le_iff₀ hn]
  have h3 := sum_root n
  have h4 : √(n:ℝ) ≤ √((n:ℝ)+1) := Real.sqrt_le_sqrt (by linarith)
  linarith

/-- The places of the maximum with a drift. -/
theorem sum_drift (n : ℕ) (μ : ℝ) :
    ∑ k ∈ Finset.range n, Real.exp (-(μ^2*((k:ℝ)+1)/2))/√((k:ℝ)+1) * |μ| ≤ 8 := by
  set a := |μ| with ha
  have ha0 : 0 ≤ a := abs_nonneg μ
  let f (k : ℕ) : ℝ := 8*(1 - 1/(1+a*√(k:ℝ)))
  have h1 : ∀ k ∈ Finset.range n, Real.exp (-(μ^2*((k:ℝ)+1)/2))/√((k:ℝ)+1) * a ≤ f (k+1) - f k := by
    intro k _
    have hk0 : (0:ℝ) ≤ k := k.cast_nonneg
    set t := √((k:ℝ)+1) with ht
    set u := √(k:ℝ) with hu
    have ht0 : 0 < t := Real.sqrt_pos.mpr (by positivity)
    have hu0 : 0 ≤ u := Real.sqrt_nonneg _
    have ht2 : t*t = k+1 := Real.mul_self_sqrt (by positivity)
    have hu2 : u*u = k := Real.mul_self_sqrt hk0
    have hut : u ≤ t := Real.sqrt_le_sqrt (by linarith)
    have hμ : μ^2*((k:ℝ)+1) = (a*t)^2 := by rw [mul_pow, sq_abs, sq t, ht2]
    rw [hμ]
    have h2 : (1+a*t)^2 * Real.exp (-((a*t)^2/2)) ≤ 4 := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
      nlinarith [Real.add_one_le_exp ((a*t)^2/2), sq_nonneg (a*t-1)]
    have h3 : f (k+1) - f k = 8*(a*(t-u))/((1+a*t)*(1+a*u)) := by
      simp only [f]; push_cast; rw [← ht, ← hu]; field_simp; ring
    have h4 : 1 ≤ 2*t*(t-u) := by nlinarith [sq_nonneg (t-u)]
    have h5 : 0 < 1+a*t := by positivity
    have h6 : 0 < 1+a*u := by positivity
    have h7 : 1+a*u ≤ 1+a*t := by gcongr
    have h8 : Real.exp (-((a*t)^2/2)) ≤ 4/(1+a*t)^2 := by
      rw [le_div_iff₀ (by positivity)]; linarith
    calc _ ≤ 4/(1+a*t)^2/t*a := by gcongr
      _ = 4*a*1/(t*(1+a*t)^2) := by field_simp
      _ ≤ 4*a*(2*t*(t-u))/(t*(1+a*t)^2) := by gcongr
      _ = 8*(a*(t-u))/((1+a*t)*(1+a*t)) := by field_simp; ring
      _ ≤ f (k+1) - f k := by
        rw [h3]
        have : 0 ≤ t-u := by linarith
        gcongr
  refine (Finset.sum_le_sum h1).trans ?_
  rw [Finset.sum_range_sub f]
  simp only [f]
  have h2 : 0 ≤ 1/(1+a*√(n:ℝ)) := by positivity
  simp only [Nat.cast_zero, Real.sqrt_zero, mul_zero, add_zero, div_one, sub_self, sub_zero]
  linarith

end OracleCount.PhiFinite
