import Greedy.GrownStopRisk

/-!
# The sums over all scales

Here l = log M. `first_sum`: the probability of a rough peak in a cell, times M l, is bounded. The jump
next to the peak has probability l^(-10), and this pays for all powers of l. `second_sum`: the same
for rough cells on larger scales, with their weights.
-/

open Set Filter
open scoped Topology
noncomputable section
namespace GrownTree

theorem sq_exp {y : ℝ} (hy : 0 ≤ y) : y^2 * Real.exp (-y) ≤ 2 := by
  have := Real.quadratic_le_exp_of_nonneg hy
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  linarith

theorem first_sum {l M n V₀ : ℝ} {J J' : ℕ} (hM : M = Real.exp l) (hl : 1 ≤ l)
    (hJ : M/l^4 < 2^(J+1)) (hJ' : (J':ℝ)+1 ≤ 4*l) (hV0 : 16 ≤ V₀) (hV : V₀^2 = 5120*Real.log l)
    (hMn : M ≤ n) :
    M*l*(2*((J'+1)*(3240*(4*√l+5)^3*Real.exp (-(V₀/8-1)^2/2)/2^J +
      2740*(4*√l+5)^2*Real.exp (-(4*√l)^2/2))) + 4*Real.exp (-(4*√l)^2/2) + 1/n^3) ≤ 40000000 := by
  have hl0 : 0 < l := by linarith
  have hM0 : 0 < M := by rw [hM]; exact Real.exp_pos _
  have hlM : l ≤ M := by rw [hM]; linarith [Real.add_one_le_exp l]
  have hM1 : 1 ≤ M := hl.trans hlM
  have hn0 : 0 < n := hM0.trans_le hMn
  have hs : 1 ≤ √l := Real.one_le_sqrt.mpr hl
  have hss : √l^2 = l := Real.sq_sqrt hl0.le
  have hsl : √l ≤ l := Real.sqrt_le_iff.mpr ⟨hl0.le, le_self_pow₀ hl two_ne_zero⟩
  have x1 : 4*√l+5 ≤ 9*√l := by linarith
  have x2 : (4*√l+5)^2 ≤ 81*l := by
    calc _ ≤ (9*√l)^2 := by gcongr
      _ = _ := by rw [mul_pow, hss]; norm_num
  have x3 : (4*√l+5)^3 ≤ 729*l^2 := by
    calc _ ≤ (9*√l)^3 := by gcongr
      _ = 729*(√l^2*√l) := by ring
      _ ≤ 729*(l*l) := by rw [hss]; gcongr
      _ = _ := by ring
  have e2 : Real.exp (-(4*√l)^2/2) = 1/M^8 := by
    rw [mul_pow, neg_div, hss, Real.exp_neg, hM, ← Real.exp_natCast_mul, one_div]; congr 2; push_cast; ring
  have e1 : Real.exp (-(V₀/8-1)^2/2) ≤ 1/l^10 := by
    have : -(V₀/8-1)^2/2 ≤ -(10*Real.log l) := by nlinarith
    refine (Real.exp_le_exp.mpr this).trans (le_of_eq ?_)
    rw [Real.exp_neg, show 10*Real.log l = Real.log (l^10) by rw [Real.log_pow]; norm_num,
      Real.exp_log (by positivity), one_div]
  have hJ2 : 1/(2:ℝ)^J ≤ 2*l^4/M := by
    rw [div_lt_iff₀ (by positivity)] at hJ
    rw [div_le_div_iff₀ (by positivity) hM0]
    calc 1*M ≤ 2^(J+1)*l^4 := by linarith
      _ = _ := by ring
  rw [e2]
  have t1 : M*l*(2*(4*l*(3240*(729*l^2)*(1/l^10)*(2*l^4/M)))) = 37791360/l^2 := by
    field_simp; norm_num
  have t2 : M*l*(2*(4*l*(2740*(81*l)*(1/M^8)))) ≤ 1775520 := by
    have : M*l*(2*(4*l*(2740*(81*l)*(1/M^8)))) = 1775520*(l^3/M^7) := by field_simp; norm_num
    rw [this]
    have : l^3/M^7 ≤ 1 := by
      rw [div_le_one (by positivity)]
      calc l^3 ≤ M^3 := by gcongr
        _ ≤ M^7 := pow_le_pow_right₀ hM1 (by norm_num)
    linarith
  have t3 : M*l*(4*(1/M^8)) ≤ 4 := by
    have : M*l*(4*(1/M^8)) = 4*(l/M^7) := by field_simp
    rw [this]
    have : l/M^7 ≤ 1 := by
      rw [div_le_one (by positivity)]; exact hlM.trans (le_self_pow₀ hM1 (by norm_num))
    linarith
  have t4 : M*l*(1/n^3) ≤ 1 := by
    rw [mul_one_div, div_le_one (by positivity)]
    calc M*l ≤ n*n := by gcongr; exact hlM.trans hMn
      _ = n^2 := by ring
      _ ≤ _ := pow_le_pow_right₀ (hM1.trans hMn) (by norm_num)
  have t5 : 37791360/l^2 ≤ 37791360 := div_le_self (by norm_num) (one_le_pow₀ hl)
  have main : 2*((J'+1)*(3240*(4*√l+5)^3*Real.exp (-(V₀/8-1)^2/2)/2^J +
      2740*(4*√l+5)^2*(1/M^8))) ≤ 2*(4*l*(3240*(729*l^2)*(1/l^10)*(2*l^4/M))) +
        2*(4*l*(2740*(81*l)*(1/M^8))) := by
    rw [← mul_add, ← mul_add, div_eq_mul_one_div _ ((2:ℝ)^J)]
    gcongr
  have := (mul_le_mul_of_nonneg_left main (show 0 ≤ M*l by positivity)).trans_eq (mul_add _ _ _)
  rw [t1] at this
  rw [mul_add, mul_add]
  linarith

theorem second_sum {l M : ℝ} {J' : ℕ} (hM : M = Real.exp l) (hl : 1 ≤ l) (hJ' : (J':ℝ)+1 ≤ 4*l)
    (m : ℕ) : M*l*∑ i ∈ Finset.range m, 8^i*(8*(((J'+(i+1) : ℕ):ℝ)+1)*Real.exp (-(3*l*8^i))) ≤
      320 := by
  have hl0 : 0 < l := by linarith
  have hM0 : 0 < M := by rw [hM]; exact Real.exp_pos _
  have term (i : ℕ) : M*l*(8^i*(8*(((J'+(i+1) : ℕ):ℝ)+1)*Real.exp (-(3*l*8^i)))) ≤
      160*(1/2)^i := by
    set y : ℝ := 8^i with hy
    have y1 : 1 ≤ y := one_le_pow₀ (by norm_num)
    have p1 : (1:ℝ) ≤ 2^i := one_le_pow₀ one_le_two
    have p2 : (i:ℝ)+1 ≤ 2^i := by exact_mod_cast Nat.lt_two_pow_self (n := i)
    have a1 : ((J'+(i+1) : ℕ):ℝ)+1 ≤ 5*l*2^i := by
      push_cast
      have b1 : 4*l*1 ≤ 4*l*2^i := by gcongr
      have b2 : 1*2^i ≤ l*(2:ℝ)^i := by gcongr
      linarith
    have a2 : Real.exp (-(3*l*y)) ≤ 1/M*Real.exp (-l)*Real.exp (-y) := by
      rw [hM, one_div, ← Real.exp_neg, ← Real.exp_add, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have b1 : l*1 ≤ l*y := by gcongr
      have b2 : 1*y ≤ l*y := by gcongr
      linarith
    have a3 := sq_exp hl0.le
    have a4 := sq_exp (show 0 ≤ y by linarith)
    have a5 : y*2^i ≤ y^2*(1/2)^i := by
      have e : (4:ℝ)^i ≤ y := pow_le_pow_left₀ (by norm_num) (by norm_num) i
      have e2 : (2:ℝ)^i = 4^i*(1/2)^i := by rw [← mul_pow]; norm_num
      calc y*2^i = y*(4^i*(1/2)^i) := by rw [← e2]
        _ ≤ y*(y*(1/2)^i) := by gcongr
        _ = _ := by ring
    calc _ ≤ M*l*(y*(8*(5*l*2^i)*(1/M*Real.exp (-l)*Real.exp (-y)))) := by gcongr
      _ = 40*(l^2*Real.exp (-l))*(y*2^i*Real.exp (-y)) := by field_simp; ring
      _ ≤ 40*2*(y^2*(1/2)^i*Real.exp (-y)) := by gcongr
      _ = 80*(1/2)^i*(y^2*Real.exp (-y)) := by ring
      _ ≤ 80*(1/2)^i*2 := by gcongr
      _ = _ := by ring
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum fun i _ => term i).trans ?_
  rw [← Finset.mul_sum]
  have h4 : ∑ i ∈ Finset.range m, ((1:ℝ)/2)^i ≤ 2 := by
    rw [geom_sum_eq (by norm_num)]
    have : (0:ℝ) < (1/2)^m := by positivity
    rw [div_le_iff_of_neg (by norm_num)]; linarith
  linarith

/-- Powers of two between Q and 2Q. -/
theorem two_pow_near {Q : ℝ} (hQ : 1 ≤ Q) : ∃ J : ℕ, Q ≤ 2^J ∧ (2:ℝ)^J ≤ 2*Q := by
  obtain ⟨i, i1, i2⟩ := exists_nat_pow_near hQ one_lt_two
  exact ⟨i+1, i2.le, by rw [pow_succ]; linarith⟩

theorem cube_rt {y : ℝ} (hy : 0 ≤ y) :
    (y^(1/3:ℝ))^3 = y ∧ (1 ≤ y → 1 ≤ y^(1/3:ℝ) ∧ y^(1/3:ℝ) ≤ y) ∧ 0 ≤ y^(1/3:ℝ) := by
  refine ⟨?_, fun h => ⟨Real.one_le_rpow h (by norm_num), ?_⟩, by positivity⟩
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hy]; norm_num
  · calc _ ≤ y^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le h (by norm_num)
      _ = y := Real.rpow_one y

end GrownTree
