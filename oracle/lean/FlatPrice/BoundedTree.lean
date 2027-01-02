import FlatPrice.Bounded

/-! # The tree for bounded densities, and its cost

`bounded_flat`: for f ≤ M, V_p(f) ≤ v and 2/3 < p ≤ 1 there is a tree whose intervals have mass at least 2K log n / n and
whose cost is at most a constant times n^(-2/3). The constant depends only on p, M, v and K. The idea is in
`FlatPrice.Bounded`. `lower_order`: a class with p > 1 is in one with p = 1. -/

open MeasureTheory Finset
noncomputable section
namespace OracleCount.PrunedTree.Flat
open Good (rest)
open TameRisk (L2Dens)
open JumpRisk (BDens)
open RoughRisk (Family RoughLE)

variable {f : ℝ → ℝ} {n j k : ℕ} {p q v r M K μ : ℝ} {i : ℕ × ℕ}

/-- **A lower order.** Since y^q ≤ 1 + y^p, V_q(f) ≤ 1 + V_p(f) for q ≤ p. -/
theorem lower_order (hq : 0 < q) (hqp : q ≤ p) (h : RoughLE f p v) : RoughLE f q (1+v) := by
  intro S hS
  have hl : ∑ I ∈ S, (I.2 - I.1) ≤ 1 := by simpa using hS.sum_mono (w := id) fun _ _ _ _ h => h
  refine le_trans ?_ (add_le_add hl (h S hS))
  rw [← sum_add_distrib]
  refine sum_le_sum fun I hI => ?_
  have hw := sub_pos.mpr (hS.sub I hI).2.1
  have hb := SharpRisk.bias_nonneg (f := f) (hS.sub I hI).2.1.le
  set w := I.2 - I.1
  set y := (SharpRisk.bias f I.1 I.2 / w)^(1/2:ℝ) / w with hy
  have y0 : 0 ≤ y := by positivity
  have e (t : ℝ) : (SharpRisk.bias f I.1 I.2 / w)^(t/2) * w^(1-t) = w * y^t := by
    have e1 : y^t = (SharpRisk.bias f I.1 I.2 / w)^(t/2) / w^t := by
      rw [hy, Real.div_rpow (Real.rpow_nonneg (div_nonneg hb hw.le) _) hw.le, ← Real.rpow_mul (div_nonneg hb hw.le),
        show 1/2*t = t/2 by ring]
    rw [e1, Real.rpow_sub hw, Real.rpow_one]; ring
  rw [e, e]
  have h1 : y^q ≤ 1 + y^p := by
    rcases le_total y 1 with h1 | h1
    · have := Real.rpow_le_one y0 h1 hq.le
      have : 0 ≤ y^p := by positivity
      linarith
    · linarith [Real.rpow_le_rpow_of_exponent_le h1 hqp]
  calc w * y^q ≤ w * (1 + y^p) := by gcongr
    _ = _ := by ring

/-! ### The tree -/

open Classical in
/-- Cut I if it may be cut, the squared distance of f from its average on I is above 1/n, and the mass is at least μ. -/
def bold (n : ℕ) (μ : ℝ) (f : ℝ → ℝ) : Finset (ℕ × ℕ) := {i ∈ allowed n | 1/n < rest f i ∧ μ ≤ mass f i}

theorem mem_bold : i ∈ bold n μ f ↔ Allowed n i ∧ 1/n < rest f i ∧ μ ≤ mass f i := by
  classical rw [bold, mem_filter, mem_allowed]

/-- Both conditions go up to larger intervals. -/
theorem bold_tree (h0 : ∀ x, 0 ≤ f x) (hl : L2Dens f) : IsTree n (bold n μ f) := by
  rintro ⟨j, k⟩ hi
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := mem_bold.mp hi
  refine ⟨⟨h1, h2⟩, fun hj => mem_bold.mpr ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, j = m+1 := ⟨j-1, by simp only at hj; omega⟩
  simp only [Nat.add_sub_cancel] at h1 h2 ⊢
  have hk : k/2 < 2^m := by rw [pow_succ] at h1; omega
  have a1 := Good.rest_nonneg hl (show 2*(k/2) < 2^(m+1) by rw [pow_succ]; omega)
  have a2 := Good.rest_nonneg hl (show 2*(k/2)+1 < 2^(m+1) by rw [pow_succ]; omega)
  have b1 := Good.mass_nonneg (fun x _ => h0 x) (show 2*(k/2) < 2^(m+1) by rw [pow_succ]; omega)
  have b2 := Good.mass_nonneg (fun x _ => h0 x) (show 2*(k/2)+1 < 2^(m+1) by rw [pow_succ]; omega)
  have a3 := Good.rest_split hl hk
  have b3 := Good.mass_split hl.int_one hk
  have a4 := sq_nonneg (coef f (m, k/2))
  have e : k = 2*(k/2) ∨ k = 2*(k/2)+1 := by omega
  refine ⟨⟨hk, (Nat.pow_le_pow_right two_pos (Nat.le_succ m)).trans h2⟩, ?_, ?_⟩
  · rcases e with e | e <;> rw [e] at h3 <;> linarith
  · rcases e with e | e <;> rw [e] at h4 <;> linarith

open Classical in
/-- A sum over some intervals that may be cut, level by level. -/
theorem sum_levels {T : Finset (ℕ × ℕ)} (hT : ∀ i ∈ T, Allowed n i) (g : ℕ × ℕ → ℝ) :
    ∑ i ∈ T, g i = ∑ j ∈ range (Nat.log 2 (n^2) + 1), ∑ k ∈ range (2^j) with (j,k) ∈ T, g (j,k) :=
  sum_finset_product _ _ _ fun ⟨j, k⟩ => by
    simp only [mem_range, mem_filter]
    exact ⟨fun h => ⟨Nat.lt_succ_of_le (Nat.le_log_of_pow_le one_lt_two (hT _ h).2), (hT _ h).1, h⟩, fun h => h.2.2⟩

/-- **The number of cuts.** -/
theorem bold_card (hl : L2Dens f) (hr : RoughLE f p v) (hp : 2/3 < p) (hv : 0 ≤ v) (hr1 : 1 ≤ r) (hn : r^3 = n) :
    (#(bold n μ f) : ℝ) ≤ (2 + v/(1-(1/2)^(3*p/2-1))) * r := by
  classical
  have h1 := sum_levels (T := bold n μ f) (fun i hi => (mem_bold.mp hi).1) fun _ => 1
  simp only [sum_const, nsmul_eq_mul, mul_one] at h1
  rw [h1]
  refine geometric_count (N := fun j => (#{k ∈ range (2^j) | (j,k) ∈ bold n μ f} : ℝ)) (by linarith) hv hr1
    (fun _ => by positivity) (fun j => ?_) (fun j => ?_) _
  · exact_mod_cast (card_filter_le _ _).trans_eq (card_range _)
  · refine level_count hl hr (by linarith) (by linarith) (filter_subset _ _) fun k hk => ?_
    rw [hn]; exact (mem_bold.mp (mem_filter.mp hk).2).2.1

/-- There are at most 2|T| + 1 leaves. -/
theorem leaves_few (T : Finset (ℕ × ℕ)) : #(leaves T) ≤ 2 * #T + 1 := by
  refine (card_le_card sdiff_subset).trans ((card_insert_le _ _).trans ?_)
  have := card_union_le (T.image low) (T.image high)
  have := card_image_le (s := T) (f := low)
  have := card_image_le (s := T) (f := high)
  omega

/-- **The bias without the floor.** -/
theorem bold_bias (h : BDens f M) (hl : L2Dens f) (hn : 0 < n) :
    bias f (bold n 0 f) ≤ (2 * #(bold n 0 f) + 1) * ((1 + M^2)/n) := by
  have hT := bold_tree (n := n) (μ := 0) h.nonneg hl
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  rw [bias_leaves hT hl.two hl.mass]
  calc _ ≤ ∑ q ∈ leaves (bold n 0 f), (1 + M^2)/n := sum_le_sum fun q hq => ?_
    _ = #(leaves (bold n 0 f)) * ((1 + M^2)/n) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := by gcongr; exact_mod_cast leaves_few _
  have hi : q.2 < 2^q.1 := (hT.leaf hq).1
  by_cases h2 : 2^q.1 ≤ n^2
  · refine (not_lt.mp fun h3 => (mem_sdiff.mp hq).2 (mem_bold.mpr ⟨⟨hi, h2⟩, h3,
      Good.mass_nonneg (fun x _ => h.nonneg x) hi⟩)).trans ?_
    gcongr; linarith [sq_nonneg M]
  · have h3 : (n:ℝ)^2 ≤ 2^q.1 := by exact_mod_cast (not_le.mp h2).le
    calc _ ≤ M^2/2^q.1 := rest_short h hl hi
      _ ≤ M^2/n := by gcongr; nlinarith
      _ ≤ _ := by gcongr; linarith

/-- **The floor.** -/
theorem bold_floor (h : BDens f M) (hl : L2Dens f) (hr : RoughLE f p v) (hp : 0 < p) (hp1 : p ≤ 1) (hM : 0 < M) (hv : 0 ≤ v)
    (hn : 2 ≤ n) (hμ : 0 < μ) :
    bias f (bold n μ f) ≤ bias f (bold n 0 f) + 5 * Real.log n * (v * (M^(2-2*p) * μ^p)) := by
  classical
  have e1 : bold n μ f = {i ∈ bold n 0 f | μ ≤ mass f i} := by
    ext i; simp only [mem_bold, mem_filter]
    exact ⟨fun h => ⟨⟨h.1, h.2.1, hμ.le.trans h.2.2⟩, h.2.2⟩, fun h => ⟨h.1.1, h.1.2.1, h.2⟩⟩
  have e2 := sum_filter_add_sum_filter_not (bold n 0 f) (fun i => μ ≤ mass f i) fun i => coef f i^2
  have h1 : ∑ i ∈ bold n 0 f with ¬ μ ≤ mass f i, coef f i^2 ≤ 5 * Real.log n * (v * (M^(2-2*p) * μ^p)) := by
    rw [sum_levels (fun i hi => (mem_bold.mp (mem_filter.mp hi).1).1)]
    have h2 (j : ℕ) : ∑ k ∈ range (2^j) with (j,k) ∈ {i ∈ bold n 0 f | ¬ μ ≤ mass f i}, coef f (j,k)^2 ≤
        v * (M^(2-2*p) * μ^p) := by
      refine light_bounded h hl hr hp hp1 hM hμ (filter_subset _ _) fun k hk => ?_
      exact (not_le.mp (mem_filter.mp (mem_filter.mp hk).2).2).le
    refine (sum_le_sum fun j _ => h2 j).trans ?_
    rw [sum_const, card_range, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (levels_le hn) (by positivity)
  rw [← e1] at e2
  simp only [bias]; linarith

theorem noise_le (h : BDens f M) (hl : L2Dens f) (hi : Inside i) : noise f n i ≤ M/n := by
  have hv : volume (cell i) ≠ ⊤ := by simp [cell]
  have h2 := setIntegral_mono_on (hl.int_one.mono_set (Good.cell_sub hi)) (integrableOn_const hv) measurableSet_Ioc
    fun x _ => h.le x
  rw [setIntegral_const, cell_real, smul_eq_mul] at h2
  have h3 : 2^i.1 * mass f i ≤ 2^i.1 * ((2^i.1)⁻¹ * M) := mul_le_mul_of_nonneg_left h2 (by positivity)
  rw [mul_inv_cancel_left₀ (by positivity)] at h3
  unfold noise; gcongr

/-- The logarithms are absorbed, since p > 2/3. -/
theorem log_order (hp : 2/3 < p) : ∃ D : ℝ, 0 < D ∧ ∀ n : ℕ, 2 ≤ n →
    Real.log n * (Real.log n / n)^p ≤ D * (1/n:ℝ)^(2/3:ℝ) := by
  have hp0 : 0 < 1+p := by linarith
  set ε := (p-2/3)/(1+p) with hε
  have hε0 : 0 < ε := div_pos (by linarith) hp0
  refine ⟨(1/ε)^(1+p), by positivity, fun n hn => ?_⟩
  have hn0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hl : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have h1 := Real.rpow_le_rpow hl.le (Real.log_le_rpow_div hn0.le hε0) hp0.le
  rw [div_eq_mul_one_div, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hn0.le,
    show ε*(1+p) = p - 2/3 by rw [hε]; field_simp, Real.rpow_add hl, Real.rpow_one] at h1
  rw [Real.div_rpow hl.le hn0.le, ← mul_div_assoc, div_le_iff₀ (by positivity), one_div (n:ℝ), Real.inv_rpow hn0.le,
    ← Real.rpow_neg hn0.le, mul_assoc, ← Real.rpow_add hn0]
  refine h1.trans_eq ?_
  rw [mul_comm]; congr 2; ring

/-- **The cost of the tree.** -/
theorem bounded_flat (hp : 2/3 < p) (hp1 : p ≤ 1) (hM : 0 < M) (hv : 0 ≤ v) (hK : 0 < K) : ∃ C : ℝ, 0 < C ∧
    ∀ f, BDens f M → RoughLE f p v → ∀ n : ℕ, 2 ≤ n →
      ∃ T, IsTree n T ∧ Massive K f n T ∧ bias f T + ∑ i ∈ T, noise f n i ≤ C * (1/n:ℝ)^(2/3:ℝ) := by
  obtain ⟨D, hD, hL⟩ := log_order hp
  have h1 : 0 < 1-(1/2:ℝ)^(3*p/2-1) := sub_pos.mpr (Real.rpow_lt_one (by norm_num) (by norm_num) (by linarith))
  set G := 2 + v/(1-(1/2)^(3*p/2-1)) with hG
  have hG0 : 0 < G := by positivity
  refine ⟨(2*G + 1) * (1+M^2) + 5 * (v * (M^(2-2*p) * ((2*K)^p * D))) + G * M, by positivity, fun f h hr n hn => ?_⟩
  have hl : L2Dens f := ⟨h.meas, h.nonneg, h.memLp, h.mass⟩
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hn0 : (0:ℝ) < n := by linarith
  have hlog : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  set μ := 2 * K * (Real.log n / n) with hμ
  have hμ0 : 0 < μ := by positivity
  set r := (n:ℝ)^(1/3:ℝ) with hr0
  have r1 : 1 ≤ r := Real.one_le_rpow hn1 (by norm_num)
  have r3 : r^3 = n := by rw [hr0, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; norm_num
  have r2 : r / n = (1/n:ℝ)^(2/3:ℝ) := by
    rw [hr0, one_div (n:ℝ), Real.inv_rpow hn0.le, ← Real.rpow_neg hn0.le, div_eq_mul_inv, ← Real.rpow_neg_one,
      ← Real.rpow_add hn0]
    norm_num
  have hT := bold_tree (n := n) (μ := μ) h.nonneg hl
  refine ⟨bold n μ f, hT, fun i hi => ?_, ?_⟩
  · refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (mem_bold.mp hi).2.2 hn0.le)
    rw [hμ]; field_simp
  have c0 := bold_card (n := n) (μ := 0) hl hr hp hv r1 r3
  have c1 := bold_card (n := n) (μ := μ) hl hr hp hv r1 r3
  rw [← hG] at c0 c1
  have a1 := bold_bias h hl (show 0 < n by omega)
  have a2 := bold_floor h hl hr (by linarith) hp1 hM hv hn hμ0
  have a3 : ∑ i ∈ bold n μ f, noise f n i ≤ #(bold n μ f) * (M/n) := by
    rw [← nsmul_eq_mul]; exact sum_le_card_nsmul _ _ _ fun i hi => noise_le h hl (hT i hi).1.1
  have a4 : μ^p = (2*K)^p * (Real.log n / n)^p := Real.mul_rpow (by positivity) (by positivity)
  rw [a4] at a2
  have a5 := hL n hn
  rw [← r2] at a5 ⊢
  calc _ ≤ (2*(G*r) + r) * ((1+M^2)/n) + 5 * (v * (M^(2-2*p) * ((2*K)^p * (D * (r/n))))) + G*r*(M/n) := by
        refine add_le_add (a2.trans (add_le_add (a1.trans ?_) ?_)) (a3.trans ?_)
        · gcongr
        · calc _ = 5 * (v * (M^(2-2*p) * ((2*K)^p * (Real.log n * (Real.log n / n)^p)))) := by ring
            _ ≤ _ := by gcongr
        · gcongr
    _ = _ := by ring

end OracleCount.PrunedTree.Flat
