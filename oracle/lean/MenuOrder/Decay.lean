import MenuOrder.Side

/-! # The numbers for the levels -/

open Set
noncomputable section
namespace OracleCount.MenuOrder

variable {f' : ℝ → ℝ} {i : ℕ}

/-- Allowed relative change of the density at level i. -/
def eta (i : ℕ) : ℝ := (1/2)^i/4

theorem eta_pos (i : ℕ) : 0 < eta i := by unfold eta; positivity
theorem eta_le (i : ℕ) : eta i ≤ 1/4 := by
  have h : ((1:ℝ)/2)^i ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  unfold eta; linarith

/-- Bound for the probability that level i-1 is not calm. -/
def dec (i : ℕ) : ℝ := Real.exp (1 - (9/4)^i/100)

theorem dec_pos (i : ℕ) : 0 < dec i := Real.exp_pos _

theorem one_le_dec : 1 ≤ dec 0 := Real.one_le_exp (by norm_num)

/-- The exponent. y is the number of cells of the block at level i, over N/n; μ is the mean count. -/
theorem expo {y μ : ℝ} (hy : 9^i ≤ 27 * top f' * y) (h : μ ≤ (1 + eta (i+1)) * lim f' (i+1) * y) :
    μ * ((1/2)^(i+1)/8 + ((1/2)^(i+1)/8)^2) - (1/2)^(i+1)/8 * (lim f' i * y - 2) ≤
      1 - (9/4)^(i+1)/100 := by
  have ht := top_ge f'
  set z : ℝ := (1/2)^(i+1) with hz
  have hz0 : 0 < z := by positivity
  have hz1 : z ≤ 1/2 := by
    rw [hz, pow_succ]
    have h : ((1:ℝ)/2)^i ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  have e1 : lim f' i = 81 * top f' * (1 + 2*z) := by rw [lim, hz, pow_succ]; ring
  have e2 : (1 + eta (i+1)) * lim f' (i+1) = 81 * top f' * ((1 + z/4)*(1+z)) := by
    unfold eta lim; rw [← hz]; ring
  have hy0 : 0 < y := by
    have : (0:ℝ) < 9^i := by positivity
    exact pos_of_mul_pos_right (this.trans_le hy) (by positivity)
  set Q := 81 * top f' * y with hQ
  have hQ0 : 0 < Q := by positivity
  have h3 : 9^i * 3 ≤ Q := by rw [hQ]; linarith
  have h4 : μ ≤ Q * ((1 + z/4)*(1+z)) := h.trans (le_of_eq (by rw [e2, hQ]; ring))
  have h5 := mul_le_mul_of_nonneg_right h4 (show 0 ≤ z/8 + (z/8)^2 by positivity)
  have e3 : lim f' i * y = Q * (1 + 2*z) := by rw [e1, hQ]; ring
  have e4 : ((9:ℝ)/4)^(i+1) = 9 * 9^i * z^2 := by
    rw [hz, div_pow, ← pow_mul, mul_comm (i+1) 2, pow_mul, pow_succ, div_eq_mul_inv, ← inv_pow]; norm_num
    ring
  have h6 : 9 * 9^i * z^2 ≤ 3 * (Q*z^2) := by nlinarith [sq_nonneg z]
  have h7 : Q * ((1 + z/4)*(1+z)) * (z/8 + (z/8)^2) - z/8 * (Q * (1+2*z)) ≤ -(3/100) * (Q*z^2) := by
    have h8 : ((1 + z/4)*(1+z)) * (z/8 + (z/8)^2) - z/8 * (1+2*z) + 3/100*z^2 ≤ 0 := by
      have e : ((1 + z/4)*(1+z)) * (z/8 + (z/8)^2) - z/8 * (1+2*z) + 3/100*z^2 =
        z^2 * (-(77/1600) + z*(13/256 + z/256)) := by ring
      rw [e]
      refine mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) ?_
      nlinarith
    nlinarith
  rw [e3, e4]
  linarith

theorem dec_sum : ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, ∑ i ∈ Finset.range m, (4000:ℝ)^i * dec i ≤ C := by
  have h : Summable fun i : ℕ => (4000:ℝ)^i * dec i := by
    have hl : 0 < Real.log 8000 := Real.log_pos (by norm_num)
    have h1 := tendsto_pow_const_div_const_pow_of_one_lt 1 (show (1:ℝ) < 9/4 by norm_num)
    have h2 := h1.eventually_lt_const (show 0 < 1/(100 * Real.log 8000) by positivity)
    have h3 : Summable fun i : ℕ => Real.exp 1 * (1/2:ℝ)^i :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    refine h3.of_norm_bounded_eventually_nat (h2.mono fun i hi => ?_)
    rw [pow_one, div_lt_div_iff₀ (by positivity) (by positivity)] at hi
    rw [Real.norm_of_nonneg (by have := dec_pos i; positivity)]
    have h4 : dec i ≤ Real.exp 1 * (1/8000:ℝ)^i := by
      have e : (1/8000:ℝ)^i = Real.exp (-(i*Real.log 8000)) := by
        rw [Real.exp_neg, Real.exp_natCast_mul, Real.exp_log (by norm_num), one_div, inv_pow]
      rw [e, ← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith)
    calc (4000:ℝ)^i * dec i ≤ 4000^i * (Real.exp 1 * (1/8000:ℝ)^i) := by gcongr
      _ = Real.exp 1 * (4000 * (1/8000:ℝ))^i := by rw [mul_pow]; ring
      _ = _ := by norm_num
  have h0 : 0 ≤ ∑' i : ℕ, (4000:ℝ)^i * dec i := tsum_nonneg fun i => by have := dec_pos i; positivity
  refine ⟨1 + ∑' i : ℕ, (4000:ℝ)^i * dec i, by linarith, fun m => ?_⟩
  have := h.sum_le_tsum (Finset.range m) fun i _ => by have := dec_pos i; positivity
  linarith

end OracleCount.MenuOrder
