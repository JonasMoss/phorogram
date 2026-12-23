module

public import Count.Powers

/-! # The size of an increment with small variance

At scale w = 2^-j a list has at most L y J^2 Q^(2/3) w^(-2/3) active cells, up to a constant. The
variance is at most μ and at most L Q w, so it is at most μ^(2β) (L Q w)^(1-2β). Bernstein's bound
for a list is of order μ^β w^(1/6-β). This can be summed over the scales for every β < 1/6. -/

open Real
noncomputable section
@[expose] public section
namespace OracleCount.GridH1

/-- A number below a and b is below their geometric mean with any weights. -/
theorem le_rpow_mul {V a b θ : ℝ} (hV : 0 ≤ V) (ha : V ≤ a) (hb : V ≤ b) (h0 : 0 ≤ θ)
    (h1 : θ ≤ 1) : V ≤ a^θ * b^(1-θ) := by
  calc V = V^θ * V^(1-θ) := by
        rw [← rpow_add_of_nonneg hV h0 (by linarith), add_sub_cancel, rpow_one]
    _ ≤ _ := mul_le_mul (rpow_le_rpow hV ha h0) (rpow_le_rpow hV hb (by linarith))
      (rpow_nonneg hV _) (rpow_nonneg (hV.trans ha) _)

theorem rpow_le_self' {a θ : ℝ} (ha : 1 ≤ a) (h1 : θ ≤ 1) : a^θ ≤ a := by
  simpa using rpow_le_rpow_of_exponent_le ha h1

variable {L Q y μ β ε V X w J m s p e q : ℝ}

/-- The arithmetic behind the rate, with the powers replaced by letters. -/
theorem boundary_letters {B v : ℝ} (hL : 1 ≤ L) (hB : L ≤ B) (hq : 1 ≤ q) (hm : 0 ≤ m)
    (hs : 0 ≤ s) (hs1 : s ≤ 1) (hp : 0 ≤ p) (he : 0 ≤ e) (hpe : p*e = s^2) (hX0 : 0 ≤ X)
    (hX : X ≤ 40*B*q^4*e) (hε : ε ≤ m*(L*p)) (hv : v ≤ 3*L*q^6*(m^2*p)) :
    boundary ε v X ≤ 44*L*B*q^5*(m*s) := by
  have hL0 : 0 < L := by linarith
  have hB0 : 0 < B := by linarith
  have hq0 : 0 < q := by linarith
  have h1 : √(2*v*X) ≤ 16*L*B*q^5*(m*s) := by
    apply sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    calc 2*v*X ≤ 2*(3*L*q^6*(m^2*p))*(40*B*q^4*e) :=
          mul_le_mul (by linarith) hX hX0 (by positivity)
      _ = 240*L*B*q^10*m^2*(p*e) := by ring
      _ ≤ 256*L^2*B^2*q^10*m^2*(p*e) := by
          have h1 : L ≤ L^2 := by nlinarith
          have h2 : B ≤ B^2 := by nlinarith
          have h3 : 0 ≤ p*e := mul_nonneg hp he
          gcongr
          norm_num
      _ = _ := by rw [hpe]; ring
  have h2 : 2*ε*X/3 ≤ 28*L*B*q^5*(m*s) := by
    calc 2*ε*X/3 ≤ 2*(m*(L*p))*(40*B*q^4*e)/3 := by
          refine div_le_div_of_nonneg_right (mul_le_mul (by linarith) hX hX0 ?_) (by norm_num)
          positivity
      _ = (80/3)*L*B*q^4*(m*s^2) := by rw [← hpe]; ring
      _ ≤ _ := by
          have h3 : s^2 ≤ s := by nlinarith
          gcongr <;> norm_num
  unfold boundary
  linarith

/-- The bound for one list in terms of the powers. -/
theorem boundary_rare {B : ℝ} (hL : 1 ≤ L) (hB : L ≤ B) (hQ : 1 ≤ Q) (hμ : 0 < μ) (hμ1 : μ ≤ 1)
    (hβ : 0 ≤ β) (hβ' : β ≤ 1/6) (hw : 0 < w) (hw1 : w ≤ 1) (hε0 : 0 ≤ ε) (hε : ε ≤ L*w)
    (hεμ : ε^2 ≤ μ) (hV0 : 0 ≤ V) (hV : V ≤ μ) (hV' : V ≤ L*Q*w) (hX0 : 0 ≤ X)
    (hX : X ≤ 40*B*(Q^(1/6:ℝ))^4*w^(-(2/3):ℝ)) :
    boundary ε (2*V+μ*w) X ≤ 44*L*B*Q^(5/6:ℝ)*(μ^β*w^(1/6-β)) := by
  have hQ0 : 0 < Q := by linarith
  have hL0 : 0 < L := by linarith
  have h2β : (0:ℝ) ≤ 2*β := by linarith
  have h2β' : 2*β ≤ 1 := by linarith
  have hq6 : (Q^(1/6:ℝ))^6 = Q := by rw [← rpow_mul_natCast hQ0.le]; norm_num
  have hq5 : (Q^(1/6:ℝ))^5 = Q^(5/6:ℝ) := by rw [← rpow_mul_natCast hQ0.le]; norm_num
  have hm2 : (μ^β)^2 = μ^(2*β) := by rw [← rpow_mul_natCast hμ.le]; congr 1; push_cast; ring
  have hs2 : w^(1-2*β) * w^(-(2/3):ℝ) = (w^(1/6-β))^2 := by
    rw [← rpow_mul_natCast hw.le, ← rpow_add hw]; congr 1; push_cast; ring
  have hsplit {a : ℝ} (ha : 1 ≤ a) : (a*w)^(1-2*β) ≤ a*w^(1-2*β) := by
    rw [mul_rpow (by linarith) hw.le]
    exact mul_le_mul_of_nonneg_right (rpow_le_self' ha (by linarith)) (rpow_nonneg hw.le _)
  rw [← hq5]
  refine boundary_letters (p := w^(1-2*β)) (e := w^(-(2/3):ℝ)) hL hB
    (one_le_rpow hQ (by norm_num)) (rpow_nonneg hμ.le _) (rpow_nonneg hw.le _)
    (rpow_le_one hw.le hw1 (by linarith)) (rpow_nonneg hw.le _) (rpow_nonneg hw.le _) hs2 hX0 hX
    ?_ ?_
  · have h1 : ε ≤ √μ := le_sqrt_of_sq_le hεμ
    have h2 := le_rpow_mul hε0 h1 hε h2β h2β'
    have h3 : (√μ)^(2*β) = μ^β := by
      rw [sqrt_eq_rpow, ← rpow_mul hμ.le]; congr 1; ring
    rw [h3] at h2
    exact h2.trans (mul_le_mul_of_nonneg_left (hsplit hL) (rpow_nonneg hμ.le _))
  · rw [hq6, hm2]
    have hLQ := one_le_mul_of_one_le_of_one_le hL hQ
    have h1 := (le_rpow_mul hV0 hV hV' h2β h2β').trans
      (mul_le_mul_of_nonneg_left (hsplit hLQ) (rpow_nonneg hμ.le _))
    have h2 := le_rpow_mul (mul_nonneg hμ.le hw.le) (mul_le_of_le_one_right hμ.le hw1)
      (mul_le_of_le_one_left hw.le hμ1) h2β h2β'
    have h3 : 0 ≤ μ^(2*β) * w^(1-2*β) := mul_nonneg (rpow_nonneg hμ.le _) (rpow_nonneg hw.le _)
    have h4 := mul_le_mul_of_nonneg_right hLQ h3
    linarith

/-- The entropy of a list, as in the chain without a weight. -/
theorem entropy_bound {k D : ℝ} (hL : 1 ≤ L) (hy : 1 ≤ y) (hJ : 1 ≤ J) (hq : 1 ≤ q)
    (he : 1 ≤ e) (hd : D ≤ L) (hk : 0 ≤ k) (h : k + 1 ≤ 6*L*y*J^2*q^4*e) :
    y + (D+2)*(k+1)*(y+J) ≤ 40*(L^2*y^2*J^3)*q^4*e := by
  have hL0 : 0 < L := by linarith
  have hy0 : 0 < y := by linarith
  have hJ0 : 0 < J := by linarith
  have hq0 : 0 < q := by linarith
  have h1 : D + 2 ≤ 3*L := by linarith
  have h2 : y + J ≤ 2*y*J := by nlinarith
  have h3 : y ≤ 4*(L^2*y^2*J^3)*q^4*e := by
    calc y = 1*(1^2*y^1*1^3)*1^4*1 := by ring
      _ ≤ _ := by gcongr <;> norm_num
  calc _ ≤ 4*(L^2*y^2*J^3)*q^4*e + 3*L*(6*L*y*J^2*q^4*e)*(2*y*J) :=
        add_le_add h3 (mul_le_mul (mul_le_mul h1 h (by positivity) (by positivity)) h2
          (by positivity) (by positivity))
    _ = _ := by ring

/-- `CellBudget.bernstein` for a variance that is also at most μ. -/
theorem rare_bernstein {j k : ℕ} {D : ℝ} (hc : CellBudget L y Q j k) (hL : 1 ≤ L) (hy : 1 ≤ y)
    (hQ : 1 ≤ Q) (hD : 0 ≤ D) (hd : D ≤ L) (hμ : 0 < μ) (hμ1 : μ ≤ 1) (hβ : 0 ≤ β)
    (hβ' : β ≤ 1/6) (hε0 : 0 ≤ ε) (he : ε ≤ L*(1/2:ℝ)^j) (hεμ : ε^2 ≤ μ) (hV0 : 0 ≤ V)
    (hV : V ≤ μ) (hV' : V ≤ L*Q*(1/2:ℝ)^j) :
    boundary ε (2*V + μ*(1/2:ℝ)^j) (y + (D+2)*((k:ℝ)+1)*(y+j+1)) ≤
      44*L^3*y^2*Q^(5/6:ℝ)*μ^β*((1+(j:ℝ))^3*((1/2:ℝ)^(1/6-β))^j) := by
  have hQ0 : 0 < Q := by linarith
  have hw : (0:ℝ) < (1/2)^j := by positivity
  have hw1 : (1/2:ℝ)^j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hJ : 1 ≤ 1+(j:ℝ) := by simp
  have hr6 : (((1/2:ℝ)^j)^(1/6:ℝ))^6 = (1/2:ℝ)^j := by
    rw [← rpow_mul_natCast hw.le]; norm_num
  have hr4 : 1/(((1/2:ℝ)^j)^(1/6:ℝ))^4 = ((1/2:ℝ)^j)^(-(2/3):ℝ) := by
    rw [← rpow_mul_natCast hw.le, rpow_neg hw.le, one_div]; norm_num
  have hq := one_le_rpow hQ (show (0:ℝ) ≤ 1/6 by norm_num)
  have hlen := hc.length hL hy hq (rpow_pos_of_pos hw _) (rpow_le_one hw.le hw1 (by norm_num))
    (by rw [← rpow_mul_natCast hQ0.le]; norm_num) hr6
  rw [div_eq_mul_one_div, hr4] at hlen
  have hX := entropy_bound hL hy hJ hq
    (one_le_rpow_of_pos_of_le_one_of_nonpos hw hw1 (by norm_num)) hd (Nat.cast_nonneg k) hlen
  have hB : L ≤ L^2*y^2*(1+(j:ℝ))^3 := by
    have h0 : 0 < L := by linarith
    calc L ≤ L^2 := by nlinarith
      _ ≤ _ := le_trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hy))
        (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hJ))
  rw [show y + j + 1 = y + (1 + (j:ℝ)) by ring]
  have h0 : 0 ≤ y := by linarith
  refine (boundary_rare hL hB hQ hμ hμ1 hβ hβ' hw hw1 hε0 he hεμ hV0 hV hV' (by positivity)
    hX).trans_eq ?_
  have hpow : ((1/2:ℝ)^j)^(1/6-β) = ((1/2:ℝ)^(1/6-β))^j := by
    rw [← rpow_natCast_mul (by norm_num), ← rpow_mul_natCast (by norm_num), mul_comm]
  rw [hpow]
  ring

/-- The sum of the increments over all scales. -/
def rareSum (β : ℝ) : ℝ := ∑' j : ℕ, (1+(j:ℝ))^3*((1/2:ℝ)^(1/6-β))^j

theorem rareSum_summable (hβ : β < 1/6) :
    Summable fun j : ℕ => (1+(j:ℝ))^3*((1/2:ℝ)^(1/6-β))^j := by
  have hr0 : (0:ℝ) < (1/2)^(1/6-β) := by positivity
  have hr : (1/2:ℝ)^(1/6-β) < 1 := rpow_lt_one (by norm_num) (by norm_num) (by linarith)
  generalize (1/2:ℝ)^(1/6-β) = r at hr0 hr
  have h1 : Summable fun j : ℕ => (j:ℝ)^3*r^j :=
    summable_pow_mul_geometric_of_norm_lt_one 3 (by rwa [norm_of_nonneg hr0.le])
  have h2 : Summable fun j : ℕ => r⁻¹*(((j+1:ℕ):ℝ)^3*r^(j+1)) :=
    ((summable_nat_add_iff (f := fun j : ℕ => (j:ℝ)^3*r^j) 1).mpr h1).mul_left r⁻¹
  refine h2.congr fun j => ?_
  rw [pow_succ r j, Nat.cast_add_one, add_comm (j:ℝ) 1]
  field_simp

/-- A telescoping sum with these increments. -/
theorem rare_chain (hβ : β < 1/6) {A : ℝ} (hA : 0 ≤ A) (M : ℕ → ℝ) (n : ℕ)
    (h0 : |M 0| ≤ A*((1+((0:ℕ):ℝ))^3*((1/2:ℝ)^(1/6-β))^0))
    (h : ∀ j < n, |M (j+1) - M j| ≤ A*((1+((j+1:ℕ):ℝ))^3*((1/2:ℝ)^(1/6-β))^(j+1))) :
    |M n| ≤ A * rareSum β := by
  have h1 : |M n| ≤ ∑ j ∈ Finset.range (n+1), A*((1+(j:ℝ))^3*((1/2:ℝ)^(1/6-β))^j) := by
    induction n with
    | zero => simpa using h0
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have h2 := ih fun j hj => h j (by omega)
      have h3 := h n (by omega)
      have h4 := abs_add_le (M n) (M (n+1) - M n)
      rw [add_sub_cancel] at h4
      linarith
  refine h1.trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left ((rareSum_summable hβ).sum_le_tsum _
    fun j _ => by positivity) hA

theorem rareSum_ge_one (hβ : β < 1/6) : 1 ≤ rareSum β := by
  have h := (rareSum_summable hβ).sum_le_tsum {0} fun j _ => by positivity
  simpa [rareSum] using h

end OracleCount.GridH1
