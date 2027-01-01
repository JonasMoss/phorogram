import PrunedTree.GoodTree
import PrunedTree.GoodLevel

/-! # A good tree from small coefficients

`good_tree`: if the Haar coefficients are small in ℓ_p with 1/p = α + b, there is a tree whose cost is n^(-rate α b) up
to a power of log n. Write s = log n / n and 2^j = s^(-x). For x ≤ 1/(2α+1) all intervals are marked, up to
x = 1/(1-b) those with large coefficients, and after that none. -/

open MeasureTheory Finset
noncomputable section
namespace OracleCount.PrunedTree.Good

variable {f : ℝ → ℝ} {α b p D s κ : ℝ} {m : ℕ}

theorem scale (h0 : 0 < s) (h1 : s < 1) : ∃ κ : ℝ, 0 < κ ∧ ∀ y : ℝ, (2:ℝ)^y = s^(-(y*κ)) := by
  have h2 : Real.log s < 0 := Real.log_neg h0 h1
  refine ⟨Real.log 2 / (-Real.log s), div_pos (Real.log_pos (by norm_num)) (by linarith), fun y => ?_⟩
  rw [Real.rpow_def_of_pos h0, Real.rpow_def_of_pos (by norm_num)]
  congr 1; have := h2.ne; field_simp

theorem scale_nat (hκ : ∀ y : ℝ, (2:ℝ)^y = s^(-(y*κ))) (j : ℕ) : (2:ℝ)^j = s^(-(j*κ)) := by
  rw [← hκ, Real.rpow_natCast]

/-- The price of a level, as a power of s. -/
theorem price_power (hκ : ∀ y : ℝ, (2:ℝ)^y = s^(-(y*κ))) (h0 : 0 < s) (h1 : s < 1) {j : ℕ} {r v : ℝ}
    (e1 : r ≤ 1 - j*κ*b - v*(1-b)) (e2 : r ≤ 2 - j*κ - v) :
    s * (2:ℝ)^(j*b) * (s^(-v))^(1-b) + s^2 * 2^j * s^(-v) ≤ 2 * s^r := by
  have a1 : s * (2:ℝ)^(j*b) * (s^(-v))^(1-b) = s^(1 - j*κ*b - v*(1-b)) := by
    rw [hκ, ← Real.rpow_mul h0.le]
    nth_rewrite 1 [← Real.rpow_one s]
    rw [← Real.rpow_add h0, ← Real.rpow_add h0]; congr 1; ring
  have a2 : s^2 * 2^j * s^(-v) = s^(2 - j*κ - v) := by
    rw [scale_nat hκ, ← Real.rpow_two, ← Real.rpow_add h0, ← Real.rpow_add h0]; congr 1
  rw [a1, a2]
  linarith [Real.rpow_le_rpow_of_exponent_ge h0 h1.le e1, Real.rpow_le_rpow_of_exponent_ge h0 h1.le e2]

/-- The sum of the small coefficients of a middle level, as a power of s. -/
theorem bias_power (hκ : ∀ y : ℝ, (2:ℝ)^y = s^(-(y*κ))) (h0 : 0 < s) (h1 : s < 1) (hα : 0 < α) (hb : 0 < b)
    {j : ℕ} {r E : ℝ} (hE : 0 < E) (e1 : r ≤ 1 - j*κ*b - (1-j*κ*(1-b))/(2*α+b)*(1-b)) :
    (E * (2:ℝ)^(-(j*(1/2-b))))^(1/(α+b)) *
      (E * (2:ℝ)^(-(j*(1/2-b))) * (s^(-((1-j*κ*(1-b))/(2*α+b))))^(-(1/(1/(α+b)))))^(2-1/(α+b)) ≤ E^2 * s^r := by
  have hab : 0 < α+b := by linarith
  have h5 : 0 < 2*α+b := by linarith
  have hA : 0 < E * (2:ℝ)^(-(j*(1/2-b))) := by positivity
  rw [Real.mul_rpow hA.le (by positivity), ← mul_assoc, ← Real.rpow_add hA, add_sub_cancel, Real.rpow_two, mul_pow,
    mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [hκ, ← Real.rpow_mul_natCast h0.le, ← Real.rpow_mul h0.le, ← Real.rpow_mul h0.le, ← Real.rpow_add h0]
  refine Real.rpow_le_rpow_of_exponent_ge h0 h1.le (e1.trans_eq ?_)
  push_cast; field_simp; ring

/-- The sum over the levels from J on. -/
theorem tail_power (hκ : ∀ y : ℝ, (2:ℝ)^y = s^(-(y*κ))) (h0 : 0 < s) (h1 : s < 1) (hp : 0 < p)
    (hp2 : p ≤ 2) (hb1 : b < 1/2) (hD : 1 ≤ D) (h : Small f p (1/2-b) D m) {J : ℕ}
    (hJ : 1/(1-b) ≤ J*κ) (M : ℕ) : ∑ i ∈ range M, level f (J+i) ≤
      D^2 * ((J:ℝ)+1)^(2*m) * (∑' i : ℕ, ((i:ℝ)+1)^(2*m) * ((2:ℝ)^(-(1-2*b)))^i) * s^(rate α b) := by
  set ρ := (2:ℝ)^(-(1-2*b)) with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρ1 : ρ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hs : Summable fun i : ℕ => ((i:ℝ)+1)^(2*m) * ρ^i := by
    have h3 := (summable_nat_add_iff 1).mpr
      (summable_pow_mul_geometric_of_norm_lt_one (2*m) (r := ρ) (by rwa [Real.norm_of_nonneg hρ0.le]))
    refine (h3.mul_left ρ⁻¹).congr fun i => ?_
    push_cast; rw [pow_succ]; field_simp
  have h4 : ∀ i, level f (J+i) ≤ D^2 * ((J:ℝ)+1)^(2*m) * s^(rate α b) * (((i:ℝ)+1)^(2*m) * ρ^i) := fun i => by
    refine (level_le (by positivity) hp hp2 (h (J+i))).trans ?_
    have a1 : (((J+i:ℕ):ℝ)+1)^(2*m) ≤ ((J:ℝ)+1)^(2*m) * ((i:ℝ)+1)^(2*m) := by
      rw [← mul_pow]; push_cast
      gcongr; nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) J) (Nat.cast_nonneg (α := ℝ) i)]
    have a2 : ((2:ℝ)^(-(((J+i:ℕ):ℝ)*(1/2-b))))^2 = (2:ℝ)^(-(J*(1-2*b))) * ρ^i := by
      rw [hρ, ← Real.rpow_mul_natCast (by norm_num), ← Real.rpow_mul_natCast (by norm_num),
        ← Real.rpow_add (by norm_num)]
      congr 1; push_cast; ring
    have a3 : (2:ℝ)^(-(J*(1-2*b))) ≤ s^(rate α b) := by
      rw [hκ]
      refine Real.rpow_le_rpow_of_exponent_ge h0 h1.le ((min_le_right _ _).trans ?_)
      calc _ = 1/(1-b) * (1-2*b) := by ring
        _ ≤ J*κ*(1-2*b) := by gcongr; linarith
        _ = _ := by ring
    rw [mul_pow, mul_pow, ← pow_mul, mul_comm m 2, a2]
    calc _ ≤ D^2 * (((J:ℝ)+1)^(2*m) * ((i:ℝ)+1)^(2*m)) * (s^(rate α b) * ρ^i) := by gcongr
      _ = _ := by ring
  calc _ ≤ ∑ i ∈ range M, D^2 * ((J:ℝ)+1)^(2*m) * s^(rate α b) * (((i:ℝ)+1)^(2*m) * ρ^i) := sum_le_sum fun i _ => h4 i
    _ = D^2 * ((J:ℝ)+1)^(2*m) * s^(rate α b) * ∑ i ∈ range M, (((i:ℝ)+1)^(2*m) * ρ^i) := by rw [mul_sum]
    _ ≤ D^2 * ((J:ℝ)+1)^(2*m) * s^(rate α b) * ∑' i : ℕ, (((i:ℝ)+1)^(2*m) * ρ^i) := by
        gcongr
        exact hs.sum_le_tsum _ fun i _ => by positivity
    _ = _ := by ring

open Classical in
/-- The tree, with its cost in powers of s and of the number of levels. -/
theorem good_tree_scale (hα : 0 < α) (hb : 0 < b) (hb1 : b < 1/2) (hab : 1/2 ≤ α+b) (hD : 1 ≤ D)
    (hf : IntegrableOn f (Set.Ioc 0 1)) (h2 : IntegrableOn (fun x => f x ^ 2) (Set.Ioc 0 1))
    (hf1 : ∫ x in (0:ℝ)..1, f x = 1) (h : Small f (1/(α+b)) (1/2-b) D m) {n : ℕ} (hs : Real.log n / n = s)
    (h0 : 0 < s) (h1 : s < 1) (hκ0 : 0 < κ) (hκ : ∀ y : ℝ, (2:ℝ)^y = s^(-(y*κ))) {J : ℕ}
    (hJ : ∀ j < J, j*κ ≤ 1/(1-b)) (hJ2 : 1/(1-b) ≤ J*κ) (hJn : ∀ j < J, 2^j ≤ n^2) :
    ∃ T, IsTree n T ∧ cost f n T ≤
      (3 + ∑' i : ℕ, ((i:ℝ)+1)^(2*m) * ((2:ℝ)^(-(1-2*b)))^i) * D^2 * ((J:ℝ)+1)^(2*m+3) * s^(rate α b) := by
  have hab0 : 0 < α+b := by linarith
  have hp : 0 < 1/(α+b) := by positivity
  have hp2 : 1/(α+b) ≤ 2 := by rw [div_le_iff₀ hab0]; linarith
  have h5 : 0 < 2*α+b := by linarith
  have h3 : 0 < 1-b := by linarith
  set r := rate α b with hr
  set v : ℕ → ℝ := fun j => (1-j*κ*(1-b))/(2*α+b) with hv
  set A : ℕ → ℝ := fun j => D * ((j:ℝ)+1)^m * (2:ℝ)^(-(j*(1/2-b))) with hAd
  have hA : ∀ j, 0 < A j := fun j => by simp only [hAd]; positivity
  set Mk : ℕ → ℕ → Prop := fun j k =>
    j*κ ≤ 1/(2*α+1) ∨ A j * (s^(-v j))^(-(1/(1/(α+b)))) < |coef f (j,k)| with hMk
  set G := (J:ℝ)+1 with hG
  have hG1 : 1 ≤ G := by simp [hG]
  have hjG : ∀ j < J, (j:ℝ)+1 ≤ G := fun j hj => by
    have : (j:ℝ) ≤ J := by exact_mod_cast hj.le
    linarith
  have hsr : 0 < s^r := by positivity
  refine ⟨tree J Mk, tree_isTree hJn, ?_⟩
  have hB : ∀ j < J, ∑ k ∈ range (2^j) with ¬ Mk j k, coef f (j,k)^2 ≤ D^2 * G^(2*m) * s^r := by
    intro j hj
    by_cases hc : j*κ ≤ 1/(2*α+1)
    · rw [filter_false_of_mem fun k _ => not_not.mpr (Or.inl hc)]; simp; positivity
    · have e1 : ∀ k, (¬ Mk j k) ↔ ¬ A j * (s^(-v j))^(-(1/(1/(α+b)))) < |coef f (j,k)| := fun k => by
        simp only [hMk, hc, false_or]
      simp only [e1]
      have hA0 := hA j
      refine (small_square (by positivity) hp hp2 (h j)).trans ?_
      refine (bias_power hκ h0 h1 hα hb (by positivity) (expo hα hb hb1 (not_le.mp hc).le (hJ j hj)).2).trans ?_
      rw [mul_pow, ← pow_mul, mul_comm m 2]
      gcongr
      exact hjG j hj
  have hP : ∀ j < J, ∑ k ∈ hull J Mk j, price f n (j,k) ≤ 2 * D * G^(m+2) * s^r := by
    intro j hj
    have hfin : ∀ N, 0 < N → (#(hull J Mk j) : ℝ) ≤ G * N →
        s * (2:ℝ)^(j*b) * N^(1-b) + s^2 * 2^j * N ≤ 2 * s^r →
        ∑ k ∈ hull J Mk j, price f n (j,k) ≤ 2 * D * G^(m+2) * s^r := by
      intro N hN c1 c2
      refine (price_level hf hf1 hp hp2 hb hb1 hD h (hull_sub j) hG1 hN c1 hs h0).trans ?_
      calc _ ≤ D * G^(m+1) * G * (2 * s^r) := by gcongr; exact hjG j hj
        _ = _ := by ring
    by_cases hc : j*κ ≤ 1/(2*α+1)
    · have hx : 0 ≤ j*κ := by positivity
      have r1 : r ≤ 1 - j*κ := by
        refine (min_le_left _ _).trans ?_
        have : 2*α/(2*α+1) = 1 - 1/(2*α+1) := by field_simp; ring
        linarith
      have hx1 : j*κ ≤ 1 := hc.trans (by rw [div_le_one (by linarith)]; linarith)
      refine hfin (s^(-(j*κ))) (by positivity) ?_ (price_power hκ h0 h1 (by linarith) (by linarith))
      rw [← scale_nat hκ]
      have : (#(hull J Mk j) : ℝ) ≤ 2^j := by exact_mod_cast (card_le_card (hull_sub j)).trans_eq (card_range _)
      nlinarith [pow_pos (two_pos (α := ℝ)) j]
    · obtain ⟨v0, r1⟩ := expo hα hb hb1 (not_le.mp hc).le (hJ j hj)
      refine hfin (s^(-v j)) (by positivity) ?_ (price_power hκ h0 h1 r1 (r1.trans ?_))
      · refine (hull_card (by positivity) fun l hl => ?_).trans
          (mul_le_mul_of_nonneg_right (by simp [hG] : (J:ℝ) ≤ G) (by positivity))
        have hle : j*κ ≤ ((j+l:ℕ):ℝ)*κ := by push_cast; nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) l) hκ0.le]
        have hc2 : ¬ ((j+l:ℕ):ℝ)*κ ≤ 1/(2*α+1) := fun hh => hc (hle.trans hh)
        simp only [hMk, hc2, false_or]
        refine (few_big (hA (j+l)) (by positivity) hp (h (j+l))).trans ?_
        refine Real.rpow_le_rpow_of_exponent_ge h0 h1.le (neg_le_neg ?_)
        simp only [hv]; gcongr
      · have a1 := hJ j hj
        rw [le_div_iff₀ h3] at a1
        have a2 : (1-j*κ*(1-b))/(2*α+b)*(2*α+b) = 1-j*κ*(1-b) := div_mul_cancel₀ _ h5.ne'
        simp only [hv]
        nlinarith [mul_nonneg v0 hα.le]
  have hR := tail_power (α := α) hκ h0 h1 hp hp2 hb1 hD h hJ2
  refine (tree_cost (B := D^2 * G^(2*m) * s^r) hf h2 hf1 (fun j hj => by convert hB j hj) hP hR).trans ?_
  set K := ∑' i : ℕ, ((i:ℝ)+1)^(2*m) * ((2:ℝ)^(-(1-2*b)))^i
  have hK : 0 ≤ K := tsum_nonneg fun i => by positivity
  have g1 : G * G^(2*m) ≤ G^(2*m+3) := by
    rw [← pow_succ']; exact pow_le_pow_right₀ hG1 (by omega)
  have g2 : G * G^(m+2) ≤ G^(2*m+3) := by
    rw [← pow_succ']; exact pow_le_pow_right₀ hG1 (by omega)
  have g3 : G^(2*m) ≤ G^(2*m+3) := pow_le_pow_right₀ hG1 (by omega)
  have g4 : D ≤ D^2 := by nlinarith
  calc _ ≤ G * (D^2 * G^(2*m) * s^r + 2 * D * G^(m+2) * s^r) + D^2 * G^(2*m) * K * s^r := by
        gcongr; simp [hG]
    _ = (D^2 * (G * G^(2*m)) + 2 * D * (G * G^(m+2)) + D^2 * G^(2*m) * K) * s^r := by ring
    _ ≤ (D^2 * G^(2*m+3) + 2 * D^2 * G^(2*m+3) + D^2 * G^(2*m+3) * K) * s^r := by gcongr
    _ = _ := by ring

/-- **A good tree.** The constant does not depend on f or n. -/
theorem good_tree (hα : 0 < α) (hb : 0 < b) (hb1 : b < 1/2) (hab : 1/2 ≤ α+b) (hD : 1 ≤ D) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ k : ℕ, ∀ n : ℕ, 3 ≤ n → ∀ f : ℝ → ℝ, IntegrableOn f (Set.Ioc 0 1) →
      IntegrableOn (fun x => f x ^ 2) (Set.Ioc 0 1) → ∫ x in (0:ℝ)..1, f x = 1 →
      Small f (1/(α+b)) (1/2-b) D m →
      ∃ T, IsTree n T ∧ cost f n T ≤ C * Real.log n ^ k * (n:ℝ)^(-rate α b) := by
  set K := ∑' i : ℕ, ((i:ℝ)+1)^(2*m) * ((2:ℝ)^(-(1-2*b)))^i with hKd
  have hK : 0 ≤ K := tsum_nonneg fun i => by positivity
  refine ⟨(3+K)*D^2*5^(2*m+3), by positivity, 2*m+4, fun n hn f hf h2 hf1 h => ?_⟩
  have hn3 : (3:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  have hL : 1 ≤ Real.log n := by
    rw [Real.le_log_iff_exp_le hn0]; linarith [Real.exp_one_lt_d9]
  have hL2 : Real.log n < n := by linarith [Real.log_le_sub_one_of_pos hn0]
  set s := Real.log n / n with hs
  have h0 : 0 < s := by positivity
  have h1 : s < 1 := (div_lt_one hn0).mpr hL2
  obtain ⟨κ, hκ0, hκ⟩ := scale h0 h1
  have h3 : 0 < 1-b := by linarith
  have hJ : ∀ j < ⌊1/(1-b)/κ⌋₊+1, (j:ℝ)*κ ≤ 1/(1-b) := fun j hj =>
    (le_div_iff₀ hκ0).mp ((Nat.le_floor_iff (by positivity)).mp (Nat.lt_succ_iff.mp hj))
  have hJ2 : 1/(1-b) ≤ ((⌊1/(1-b)/κ⌋₊+1 : ℕ):ℝ)*κ :=
    (div_le_iff₀ hκ0).mp (by push_cast; exact (Nat.lt_floor_add_one _).le)
  have hJr : ∀ j < ⌊1/(1-b)/κ⌋₊+1, (2:ℝ)^j ≤ (n:ℝ)^2 := fun j hj => by
    rw [scale_nat hκ]
    have a1 : 1/(1-b) ≤ 2 := by rw [div_le_iff₀ h3]; linarith
    calc _ ≤ s^(-2:ℝ) := Real.rpow_le_rpow_of_exponent_ge h0 h1.le (by linarith [hJ j hj])
      _ = (n:ℝ)^2 / Real.log n ^ 2 := by rw [Real.rpow_neg h0.le, Real.rpow_two, hs, div_pow, inv_div]
      _ ≤ _ := div_le_self (by positivity) (one_le_pow₀ hL)
  obtain ⟨T, hT, hc⟩ := good_tree_scale hα hb hb1 hab hD hf h2 hf1 h hs.symm h0 h1 hκ0 hκ hJ hJ2
    fun j hj => by exact_mod_cast hJr j hj
  refine ⟨T, hT, hc.trans ?_⟩
  have hJL : ((⌊1/(1-b)/κ⌋₊+1 : ℕ):ℝ) + 1 ≤ 5 * Real.log n := by
    have a1 := Real.log_le_log (by positivity) (hJr _ (Nat.lt_succ_self _))
    rw [Real.log_pow, Real.log_pow] at a1
    push_cast at a1 ⊢
    nlinarith [Real.log_two_gt_d9, Nat.cast_nonneg (α := ℝ) ⌊1/(1-b)/κ⌋₊]
  have hr0 := rate_nonneg hα hb hb1
  have hr1 := rate_le_one (α := α) hb hb1
  have hsr : s^(rate α b) ≤ Real.log n * (n:ℝ)^(-rate α b) := by
    rw [hs, Real.div_rpow (by linarith) hn0.le, Real.rpow_neg hn0.le, ← div_eq_mul_inv]
    gcongr
    exact (Real.rpow_le_rpow_of_exponent_le hL hr1).trans_eq (Real.rpow_one _)
  calc _ ≤ (3+K)*D^2*(5*Real.log n)^(2*m+3)*(Real.log n * (n:ℝ)^(-rate α b)) := by gcongr
    _ = _ := by rw [mul_pow]; ring

end OracleCount.PrunedTree.Good
