import WindowCuts.Tail

/-! # A little freedom helps greedy splitting and hurts CART

The proof compares both trees with the tree that always cuts at the middle, node by node, down to bins of
length of order √ε. See oracle/notes/window-cuts.md, "The theorem". -/

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace OracleCount.RandomCuts.WindowCuts
open Penalised.Local (Path wiener)

variable {ε l : ℝ}

theorem deep_le (h0 : 0 ≤ ε) (hl : 0 < l) (K : ℕ) (h : 256*ε*2^K ≤ 1) : deep ε K l ≤ l^3/(4*(2^K)^2) := by
  have y0 : (0:ℝ) < 2^K := by positivity
  have hK : (K:ℝ) ≤ 2^K := by exact_mod_cast K.lt_two_pow_self.le
  have k1 : (1+2*ε)^(3*K) ≤ 3 := by
    calc (1+2*ε)^(3*K) ≤ Real.exp (2*ε)^(3*K) := by gcongr; linarith [Real.add_one_le_exp (2*ε)]
      _ = Real.exp (6*ε*K) := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      _ ≤ Real.exp 1 := Real.exp_le_exp.mpr (by
          have : ε*K ≤ ε*2^K := by gcongr
          linarith)
      _ ≤ 3 := by linarith [Real.exp_one_lt_d9]
  have e : deep ε K l = (1+2*ε)^(3*K)*(l^3/(12*(2^K)^2)) := by
    unfold deep
    rw [show (1/2+ε) = (1+2*ε)/2 by ring, div_pow, pow_mul' (1+2*ε) 3 K]
    field_simp
  rw [e]
  calc _ ≤ 3*(l^3/(12*(2^K)^2)) := by gcongr
    _ = _ := by field_simp; norm_num

/-- A depth at which the bins are long compared with ε, but short compared with 1. -/
theorem depth (hl : 0 < l) {δ κ : ℝ} (hδ : 0 < δ) (hκ : 0 < κ) : ∃ ε0 > 0, ∀ ε, 0 < ε → ε ≤ ε0 → ∃ d : ℕ, 256*ε*2^(d+2) ≤ 1 ∧
    2^(d+3)*ε ≤ 2*δ*√ε ∧ deep ε (d+2) l ≤ κ*√ε ∧ deep 0 (d+2) l ≤ κ*√ε := by
  set q := min (δ/4) (min (1/(256*δ)) (κ*δ^2/l^3))
  have q0 : 0 < q := by simp only [q]; positivity
  refine ⟨q^2, by positivity, fun ε h0 h => ?_⟩
  have s0 : 0 < √ε := Real.sqrt_pos.mpr h0
  have ss : √ε*√ε = ε := Real.mul_self_sqrt h0.le
  have sq : √ε ≤ q := by rw [← Real.sqrt_sq q0.le]; exact Real.sqrt_le_sqrt h
  have q1 : √ε ≤ δ/4 := sq.trans (min_le_left _ _)
  have q2 : √ε ≤ 1/(256*δ) := sq.trans ((min_le_right _ _).trans (min_le_left _ _))
  have q3 : √ε ≤ κ*δ^2/l^3 := sq.trans ((min_le_right _ _).trans (min_le_right _ _))
  rw [le_div_iff₀ (by positivity)] at q2 q3
  have x4 : 4 ≤ δ/√ε := by rw [le_div_iff₀ s0]; linarith
  obtain ⟨n, n1, n2⟩ := exists_nat_pow_near (by linarith : 1 ≤ δ/√ε) (by norm_num : (1:ℝ) < 2)
  have hn : 2 ≤ n := by
    by_contra hc
    have : (2:ℝ)^(n+1) ≤ 2^2 := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have y0 : (0:ℝ) < 2^(d+2) := by positivity
  rw [le_div_iff₀ s0] at n1
  rw [div_lt_iff₀ s0] at n2
  have k0 : 2^(d+2)*ε ≤ δ*√ε := by
    calc 2^(d+2)*ε = 2^(d+2)*√ε*√ε := by rw [mul_assoc, ss]
      _ ≤ _ := by gcongr
  have k1 : 256*ε*2^(d+2) ≤ 1 := by linarith
  have k2 : l^3/(4*(2^(d+2))^2) ≤ κ*√ε := by
    have a1 : δ ≤ 2*(2^(d+2)*√ε) := by rw [pow_succ] at n2; linarith
    have a2 : δ^2 ≤ (2*(2^(d+2)*√ε))^2 := by gcongr
    have a3 : (2*(2^(d+2)*√ε))^2 = 4*(2^(d+2))^2*ε := by
      rw [mul_pow, mul_pow, Real.sq_sqrt h0.le]; ring
    rw [div_le_iff₀ (by positivity)]
    have a4 : √ε*(√ε*l^3) ≤ √ε*(κ*δ^2) := by gcongr
    have a5 : κ*√ε*δ^2 ≤ κ*√ε*(4*(2^(d+2))^2*ε) := by rw [← a3]; gcongr
    have a6 : ε*l^3 ≤ ε*(κ*√ε*(4*(2^(d+2))^2)) := by
      calc ε*l^3 = √ε*(√ε*l^3) := by rw [← mul_assoc, ss]
        _ ≤ κ*√ε*δ^2 := a4.trans_eq (by ring)
        _ ≤ _ := a5.trans_eq (by ring)
    exact le_of_mul_le_mul_left a6 h0
  refine ⟨d, k1, ?_, (deep_le h0.le hl _ k1).trans k2, (deep_le le_rfl hl _ (by simp)).trans k2⟩
  rw [show (2:ℝ)^(d+3)*ε = 2*(2^(d+2)*ε) by ring]; linarith

/-- **CART with the best pruning gets worse by order √ε.** -/
theorem cart_worse (hl : 0 < l) : ∃ c > 0, ∃ C, ∃ ε0 > 0, ∀ ε, 0 < ε → ε ≤ ε0 →
    cartCost 0 l + c*√ε ≤ cartCost ε l ∧ cartCost ε l ≤ cartCost 0 l + C*√ε := by
  obtain ⟨c, hc, C, hC, low⟩ := cart_loss hl
  obtain ⟨ε0, e0, dep⟩ := depth hl (δ := c/(8*C)) (κ := c/4) (by positivity) (by positivity)
  have K0 := con_pos hl
  refine ⟨c/2, by positivity, c/4+con l*(2*(c/(8*C))+2*l^2), ε0, e0, fun ε h0 h => ?_⟩
  obtain ⟨d, k1, k2, k3, k4⟩ := dep ε h0 h
  have pw : (1:ℝ) ≤ 2^(d+2) := one_le_pow₀ (by norm_num)
  have h2 : 256*ε ≤ 1 := by nlinarith
  have A := (cart_near h0.le (by linarith) hl (d+2)).2
  have B := (cart_near le_rfl (by norm_num) hl (d+2)).2
  rw [trim_zero_mean hl] at B
  have s0 := Real.sqrt_nonneg ε
  constructor
  · have := low ε h0 d k1
    have : C*(2^(d+3)*ε) ≤ C*(2*(c/(8*C))*√ε) := by gcongr
    have e : C*(2*(c/(8*C))*√ε) = c/4*√ε := by field_simp; norm_num
    linarith [A.1, B.2]
  · have hD : Cap 0 l (4*ε*l) fun _ => l^3 := ⟨measurable_const, fun _ _ _ => rfl, fun _ => by positivity⟩
    have G := (cart_all h0 (by linarith) hl (d+2) (r := l) (by
      calc 256*ε*l*2^(d+2) = 256*ε*2^(d+2)*l := by ring
        _ ≤ 1*l := by gcongr
        _ = l := one_mul l) le_rfl le_rfl (Frame.whole hl) hD).2
    have tr : ∫ W : Path, min (l^3) (dtree ε (d+2) (fun _ => 0) (fun _ => l) W) ∂wiener = ∫ W : Path, trim ε W (d+2) 0 l ∂wiener := by
      congr 1; ext W; exact trim_large h0 (by linarith) hl (d+2) W
    rw [tr, integral_const, probReal_univ, one_smul, capped_large hl] at G
    have : con l*((2^(d+2+1)-1)*ε+2*l^2*√ε) ≤ con l*(2*(c/(8*C))*√ε+2*l^2*√ε) := by
      refine mul_le_mul_of_nonneg_left ?_ K0.le
      have : (2^(d+2+1)-1)*ε = 2^(d+3)*ε - ε := by ring
      linarith
    linarith [A.2, B.1]

/-- **Greedy splitting with known f gets better by order √ε.** -/
theorem greedy_better (hl : 0 < l) : ∃ c > 0, ∃ C, ∃ ε0 > 0, ∀ ε, 0 < ε → ε ≤ ε0 →
    greedyCost 0 l - C*√ε ≤ greedyCost ε l ∧ greedyCost ε l ≤ greedyCost 0 l - c*√ε := by
  obtain ⟨c, hc, C, hC, low⟩ := greedy_gain hl
  obtain ⟨ε0, e0, dep⟩ := depth hl (δ := c/(8*C)) (κ := c/4) (by positivity) (by positivity)
  have K0 := con_pos hl
  refine ⟨c/2, by positivity, c/4+con l*(2*(c/(8*C))+2*l^2), ε0, e0, fun ε h0 h => ?_⟩
  obtain ⟨d, k1, k2, k3, k4⟩ := dep ε h0 h
  have pw : (1:ℝ) ≤ 2^(d+2) := one_le_pow₀ (by norm_num)
  have h2 : 256*ε ≤ 1 := by nlinarith
  have A := (greedy_near h0.le (by linarith) hl (d+2)).2
  have B := (greedy_near le_rfl (by norm_num) hl (d+2)).2
  rw [slim_zero_mean hl] at B
  have s0 := Real.sqrt_nonneg ε
  constructor
  · have E : Factor 0 l (4*ε*l) fun _ => 1 := ⟨measurable_const, fun _ _ _ => rfl, fun _ => zero_le_one, fun _ => le_rfl⟩
    have G := (greedy_all h0 (by linarith) hl (d+2) (r := l) (by
      calc 256*ε*l*2^(d+2) = 256*ε*2^(d+2)*l := by ring
        _ ≤ 1*l := by gcongr
        _ = l := one_mul l) le_rfl le_rfl (Frame.whole hl) E).2
    simp only [one_mul, integral_const, probReal_univ, one_smul, mul_one] at G
    change _ ≤ ∫ W : Path, slim ε W (d+2) 0 l ∂wiener + _ at G
    have : con l*((2^(d+2+1)-1)*ε+2*l^2*√ε) ≤ con l*(2*(c/(8*C))*√ε+2*l^2*√ε) := by
      refine mul_le_mul_of_nonneg_left ?_ K0.le
      have : (2^(d+2+1)-1)*ε = 2^(d+3)*ε - ε := by ring
      linarith
    linarith [A.1, B.2]
  · have := low ε h0 (d+1) k1
    have : C*(2^(d+1+2)*ε) ≤ C*(2*(c/(8*C))*√ε) := by gcongr
    have e : C*(2*(c/(8*C))*√ε) = c/4*√ε := by field_simp; norm_num
    linarith [A.2, B.1]

/-- **A little freedom helps greedy splitting and hurts CART.** The bins of a tree on [0,l] may be cut only at
fractions within ε of 1/2. For small ε, the tree that is grown on the data x²/2 + W(x) and then pruned in the
best way costs more than the tree with ε = 0, which cuts at the middle, by order √ε. Greedy splitting with known
f costs less than with ε = 0, also by order √ε. -/
theorem window_cuts (hl : 0 < l) : ∃ c > 0, ∃ C, ∃ ε0 > 0, ∀ ε, 0 < ε → ε ≤ ε0 →
    (cartCost 0 l + c*√ε ≤ cartCost ε l ∧ cartCost ε l ≤ cartCost 0 l + C*√ε) ∧
    (greedyCost 0 l - C*√ε ≤ greedyCost ε l ∧ greedyCost ε l ≤ greedyCost 0 l - c*√ε) := by
  obtain ⟨c1, h1, C1, e1, p1, k1⟩ := cart_worse hl
  obtain ⟨c2, h2, C2, e2, p2, k2⟩ := greedy_better hl
  refine ⟨min c1 c2, lt_min h1 h2, max C1 C2, min e1 e2, lt_min p1 p2, fun ε h0 h => ?_⟩
  have s0 := Real.sqrt_nonneg ε
  have a := k1 ε h0 (h.trans (min_le_left _ _))
  have b := k2 ε h0 (h.trans (min_le_right _ _))
  have m1 := mul_le_mul_of_nonneg_right (min_le_left c1 c2) s0
  have m2 := mul_le_mul_of_nonneg_right (min_le_right c1 c2) s0
  have m3 := mul_le_mul_of_nonneg_right (le_max_left C1 C2) s0
  have m4 := mul_le_mul_of_nonneg_right (le_max_right C1 C2) s0
  exact ⟨⟨by linarith [a.1], by linarith [a.2]⟩, ⟨by linarith [b.1], by linarith [b.2]⟩⟩

/-- The costs are means of integrable functions. -/
theorem costs_integrable (h0 : 0 ≤ ε) (h1 : ε < 1/2) (hl : 0 < l) :
    Integrable (fun W : Path => ⨅ d, kept ε W d 0 l) wiener ∧ Integrable (fun W : Path => ⨅ d, grown ε W d 0 l) wiener :=
  ⟨(cart_near h0 h1 hl 0).1, (greedy_near h0 h1 hl 0).1⟩

/-- **Example.** The interval [0,1]. For all small windows, CART is worse than with cuts at the middle, and greedy
splitting is better. -/
theorem unit_interval : ∃ ε0 > 0, ∀ ε, 0 < ε → ε ≤ ε0 → cartCost 0 1 < cartCost ε 1 ∧ greedyCost ε 1 < greedyCost 0 1 := by
  obtain ⟨c, hc, C, e, he, h⟩ := window_cuts one_pos
  refine ⟨e, he, fun ε h0 h1 => ?_⟩
  have k := h ε h0 h1
  have : 0 < c*√ε := by positivity
  exact ⟨by linarith [k.1.1], by linarith [k.2.2]⟩

end OracleCount.RandomCuts.WindowCuts
