import Greedy.GrownSizes

/-!
# The bound of `scales_risk` at the chosen sizes

Every term is at most a constant times (log l)^(2/3)/r^2, with r = n^(1/3) and l = log M.
-/

open Set Filter
noncomputable section
namespace GrownTree
open GrownNoise

/-- The bound for the probability of a rough peak in one cell. -/
def peakP (n J J' : ℕ) (l : ℝ) : ℝ :=
  2*((J'+1)*(3240*(4*√l+5)^3*Real.exp (-(√(5120*Real.log l)/8-1)^2/2)/2^J +
    2740*(4*√l+5)^2*Real.exp (-(4*√l)^2/2))) + 4*Real.exp (-(4*√l)^2/2) + 1/(n:ℝ)^3

/-- The bound for the probability of a rough cell on scale i. -/
def roughP (n J' : ℕ) (l : ℝ) (i : ℕ) : ℝ :=
  8*(((J'+(i+1) : ℕ):ℝ)+1)*Real.exp (-(3*l*8^i)) + 1/(n:ℝ)^3

theorem cells_sum {n u J J' m : ℕ} {b β δ D l M r ρ H₁ θ q w₀ : ℝ}
    (z : Fits n u J J' m b β D l M r ρ H₁ θ q w₀) (hu : 0 < u) (hr : 0 < r) (hrn : r^3 = n)
    (hM : M = Real.exp l) (hl : 3 ≤ l) (hδ : 0 < δ) (hH : 0 < H₁) (hH3 : H₁^3 = δ*l/r^3) :
    ((n/u+1 : ℕ):ℝ)*(H₁^3*peakP n J J' l + ∑ i ∈ Finset.range m, (2^(i+1)*H₁)^3*roughP n J' l i) ≤
      (160010240*δ+32)/r^2 := by
  have hl0 : 0 < l := by linarith
  have hM1 : 1 ≤ M := by rw [hM]; exact Real.one_le_exp hl0.le
  have hn' : 0 < (n:ℝ) := by rw [← hrn]; positivity
  have hu' : (0:ℝ) < u := by exact_mod_cast hu
  have hr1 : 1 ≤ r := by linarith [z.lr]
  have hlog : 1 ≤ Real.log l := by
    rw [Real.le_log_iff_exp_le hl0]; linarith [Real.exp_one_lt_three]
  have cells : ((n/u+1 : ℕ):ℝ) ≤ 4*(r*M) := by
    have h1 : ((n/u : ℕ):ℝ) ≤ n/u := Nat.cast_div_le
    have h2 : (n:ℝ)/u ≤ 2*(r*M) := by rw [div_le_iff₀ hu']; linarith [z.u1]
    have h3 : 1 ≤ r*M := one_le_mul_of_one_le_of_one_le hr1 hM1
    push_cast; linarith
  have f1 : M*l*peakP n J J' l ≤ 40000000 := by
    refine first_sum hM (by linarith) z.J1 z.J3 (Real.le_sqrt_of_sq_le (by linarith)) ?_ z.Mn
    exact Real.sq_sqrt (by linarith)
  have f2 := second_sum hM (by linarith) z.J3 m
  have p0 : 0 ≤ peakP n J J' l := by unfold peakP; positivity
  have r0 (i : ℕ) : 0 ≤ roughP n J' l i := by unfold roughP; positivity
  have small : ∑ i ∈ Finset.range m, (2^(i+1)*H₁)^3*(1/(n:ℝ)^3) ≤ 8/(n:ℝ)^2 := by
    calc _ ≤ ∑ i ∈ Finset.range m, 8/(n:ℝ)^3 := by
          refine Finset.sum_le_sum fun i hi => ?_
          have h1 := pow_le_one₀ (n := 3) (by positivity) (z.m1 i (Finset.mem_range.mp hi))
          have h2 : (2^(i+1)*H₁)^3 = 8*(2^i*H₁)^3 := by rw [pow_succ]; ring
          rw [h2, mul_one_div]; gcongr; linarith
      _ = m*(8/(n:ℝ)^3) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ n*(8/(n:ℝ)^3) := by gcongr; exact_mod_cast z.m2
      _ = _ := by field_simp
  have split : ∑ i ∈ Finset.range m, (2^(i+1)*H₁)^3*roughP n J' l i =
      8*H₁^3*∑ i ∈ Finset.range m, 8^i*(8*(((J'+(i+1) : ℕ):ℝ)+1)*Real.exp (-(3*l*8^i))) +
        ∑ i ∈ Finset.range m, (2^(i+1)*H₁)^3*(1/(n:ℝ)^3) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h2 : (2^(i+1)*H₁)^3 = 8*H₁^3*8^i := by
      rw [show (8:ℝ)^i = (2^i)^3 by rw [← pow_mul, mul_comm, pow_mul]; norm_num, pow_succ]; ring
    unfold roughP; rw [h2]; ring
  have tot0 : 0 ≤ H₁^3*peakP n J J' l + ∑ i ∈ Finset.range m, (2^(i+1)*H₁)^3*roughP n J' l i :=
    add_nonneg (by positivity) (Finset.sum_nonneg fun i _ => mul_nonneg (by positivity) (r0 i))
  refine (mul_le_mul_of_nonneg_right cells tot0).trans ?_
  rw [split]
  set S := ∑ i ∈ Finset.range m, 8^i*(8*(((J'+(i+1) : ℕ):ℝ)+1)*Real.exp (-(3*l*8^i)))
  set S' := ∑ i ∈ Finset.range m, (2^(i+1)*H₁)^3*(1/(n:ℝ)^3)
  clear_value S S'
  have g1 : 4*(r*M)*S' ≤ 32/r^2 := by
    calc 4*(r*M)*S' ≤ 4*(r*M)*(8/(n:ℝ)^2) := by gcongr
      _ ≤ 4*(r*n)*(8/(n:ℝ)^2) := by
          have := z.Mn
          gcongr
      _ = _ := by rw [← hrn]; field_simp; norm_num
  calc 4*(r*M)*(H₁^3*peakP n J J' l + (8*H₁^3*S + S'))
      = 4*δ/r^2*(M*l*peakP n J J' l) + 32*δ/r^2*(M*l*S) + 4*(r*M)*S' := by
        rw [hH3]; field_simp; ring
    _ ≤ 4*δ/r^2*40000000 + 32*δ/r^2*320 + 32/r^2 := by gcongr
    _ = _ := by ring

theorem total_sum {K A α β δ c l r g G S : ℝ} (hA : 0 ≤ A) (hα : 0 < α) (hβ : 0 < β) (hδ : 0 < δ)
    (hl : 3 ≤ l) (hr : 0 < r) (hlr : l ≤ r) (hg : g = (α*Real.log l)^(1/3:ℝ)) (hg1 : 1 ≤ g)
    (hG : G^3 = δ*l) (hc : 0 ≤ c) (hS : S ≤ (160010240*δ+32)/r^2) :
    2*K^2*((g/r)^2 + 2*S + (G/r)^2*(c*(G/r)+G/r) + (G/r)^3*(2+2/(β*(δ*l/r)))) +
        2*(A/(r^3*(β*(g/r)))) ≤
      (2*K^2*(α^(2/3:ℝ) + (2*(160010240*δ+32) + (c+3)*δ + 2/β)) + 2*A/β) *
        Real.log l^(2/3:ℝ)/r^2 := by
  have hl0 : 0 < l := by linarith
  have hlog : 1 ≤ Real.log l := by
    rw [Real.le_log_iff_exp_le hl0]; linarith [Real.exp_one_lt_three]
  have e1 : (g/r)^2 = α^(2/3:ℝ)*Real.log l^(2/3:ℝ)/r^2 := by
    rw [div_pow, hg, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      ← Real.mul_rpow hα.le (by linarith)]
    norm_num
  have hy : 1 ≤ Real.log l^(2/3:ℝ) := Real.one_le_rpow hlog (by norm_num)
  set y := Real.log l^(2/3:ℝ)
  clear_value y
  have e2 : (G/r)^3 = δ*l/r^3 := by rw [div_pow, hG]
  have e3 : δ*l/r^3 ≤ δ/r^2 := by
    calc δ*l/r^3 ≤ δ*r/r^3 := by gcongr
      _ = _ := by field_simp
  have e4 : (G/r)^2*(c*(G/r)+G/r) + (G/r)^3*(2+2/(β*(δ*l/r))) = (c+3)*(δ*l/r^3) + 2/β/r^2 := by
    calc _ = (c+3)*(G/r)^3 + (G/r)^3*(2/(β*(δ*l/r))) := by ring
      _ = (c+3)*(δ*l/r^3) + δ*l/r^3*(2/(β*(δ*l/r))) := by rw [e2]
      _ = _ := by congr 1; field_simp
  have e5 : A/(r^3*(β*(g/r))) ≤ A/β/r^2 := by
    have : r^3*(β*(g/r)) = β*g*r^2 := by field_simp
    rw [this, div_div]
    gcongr
    exact le_mul_of_one_le_right hβ.le hg1
  have e6 : (c+3)*(δ*l/r^3) ≤ (c+3)*(δ/r^2) := by gcongr
  set W := 2*(160010240*δ+32) + (c+3)*δ + 2/β with hW
  have hW0 : 0 ≤ W := by positivity
  have e7 : (g/r)^2 + 2*S + (G/r)^2*(c*(G/r)+G/r) + (G/r)^3*(2+2/(β*(δ*l/r))) ≤
      (α^(2/3:ℝ)*y + W)/r^2 := by
    have : (α^(2/3:ℝ)*y + W)/r^2 = α^(2/3:ℝ)*y/r^2 + 2*((160010240*δ+32)/r^2) +
      (c+3)*(δ/r^2) + 2/β/r^2 := by rw [hW]; ring
    rw [this, e1]; linarith
  calc _ ≤ 2*K^2*((α^(2/3:ℝ)*y + W)/r^2) + 2*(A/β/r^2) := by gcongr
    _ ≤ 2*K^2*((α^(2/3:ℝ)*y + W*y)/r^2) + 2*(A/β*y/r^2) := by
      have h1 : W ≤ W*y := le_mul_of_one_le_right hW0 hy
      have h2 : A/β ≤ A/β*y := le_mul_of_one_le_right (by positivity) hy
      gcongr
    _ = _ := by ring

end GrownTree
