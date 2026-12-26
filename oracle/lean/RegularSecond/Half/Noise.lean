module

public import RegularSecond.Half.Window

/-! # The noise bound

Off one event the noise of every grid with H ≤ h ≤ 1 is close to its mean from below. -/

open MeasureTheory Real Set
open scoped BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond

variable {f f' : ℝ → ℝ}

theorem budget_sum (hf : DensityHalf f f') (hlog : LogMoment f (1/6)) : ∃ B : ℝ, 1 ≤ B ∧
    ∀ {n K : ℕ}, 3 ≤ n → (K:ℝ) ≤ 3 * log n →
      ∑ k ∈ Finset.range K, budget f f' n (n ^ 2 ^ k) ≤ B := by
  obtain ⟨B, hB, hB1, -⟩ := exists_total f f'
  refine ⟨3 * B + 3, by linarith, fun {n K} hn hK => ?_⟩
  have hL : 0 < log n := log_pos (by exact_mod_cast (by omega : 1 < n))
  unfold budget
  rw [Finset.sum_add_distrib]
  have h1 := sum_shells (summable_total hf hlog) (total_nonneg hf.toDensity) hn K
  have h2 : ∑ _k ∈ Finset.range K, 1 / log n ≤ 3 := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one_div, div_le_iff₀ hL]
    exact hK
  linarith

theorem noise_bound (hf : DensityHalf f f') (hlog : LogMoment f (1/6)) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {n K : ℕ} {H : ℝ}, 81 ≤ n → 1 / (n:ℝ) ≤ H → 16 ≤ n * H ^ 2 → (K:ℝ) ≤ 3 * log n →
    ∃ E : Set (Fin n → ℝ), (sampleLaw f n).real E ≤ C * 2 ^ K / n ^ 4 ∧
    ∃ V : (Fin n → ℝ) → ℝ, (∀ X, 0 ≤ V X) ∧ Integrable V (sampleLaw f n) ∧
      ∫ X, V X ∂sampleLaw f n ≤ C / 2 ^ K ∧
      ∀ X ∉ E, ∀ h a, H ≤ h → h ≤ 1 → 1 / (n * h) - noise f h a X ≤
        C * √(log n) / (n * √h) + C * (log n * (2 ^ K * log n) ^ (1/6 : ℝ)) / n +
          C * 2 ^ K / (n ^ 3 * h) + V X := by
  obtain ⟨K₁, hK₁, H₁⟩ := shell_step hf hlog
  obtain ⟨K₂, hK₂, H₂⟩ := far_step hf hlog
  obtain ⟨K₃, hK₃, H₃⟩ := core_step hf
  obtain ⟨B, hB, HB⟩ := budget_sum hf hlog
  refine ⟨2 * K₁ + 2 * K₂ + K₃ + 1344 * B + 14, by positivity, ?_⟩
  intro n K H hn hnH hnH2 hK
  have hs' := hf.isProbability_sample n
  have hn1 : (1:ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have hn0 : (0:ℝ) < n := by linarith
  have hL : 0 < log n := log_pos hn1
  have hL1 : 1 ≤ log n := by
    rw [← log_exp 1]
    refine log_le_log (exp_pos _) (exp_one_lt_d9.le.trans ?_)
    have : (81:ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hH : 0 < H := lt_of_lt_of_le (by positivity) hnH
  have hsum := HB (n := n) (K := K) (by omega) hK
  let b : ℕ → ℤ := fun k => ((n ^ 2 ^ k : ℕ) : ℤ)
  have hbs (k : ℕ) : b (k + 1) = b k ^ 2 := by
    simp only [b]; push_cast; rw [← pow_mul, pow_succ]
  have hb1 (k : ℕ) : 1 ≤ b k := by
    have : 1 ≤ n ^ 2 ^ k := Nat.one_le_pow _ _ (by omega)
    change (1:ℤ) ≤ ((n ^ 2 ^ k : ℕ) : ℤ)
    exact_mod_cast this
  have hbm : Monotone b := monotone_nat_of_le_succ fun k => by
    rw [hbs]; nlinarith [hb1 k]
  have hb0 : b 0 = n := by simp [b]
  have hp (k : ℕ) := H₁ (n := n) (k := k) (H := H) (u := b k) (v := b (k + 1)) hn hnH hnH2
    fun j hj => by
      obtain ⟨j1, j2⟩ := Finset.mem_Ico.mp hj
      rw [hbs] at j2
      have := hb1 k
      rw [abs_of_nonneg (by omega)]
      exact ⟨j1, j2.le⟩
  have hm (k : ℕ) := H₁ (n := n) (k := k) (H := H) (u := -(b (k + 1))) (v := -(b k)) hn hnH hnH2
    fun j hj => by
      obtain ⟨j1, j2⟩ := Finset.mem_Ico.mp hj
      rw [hbs] at j1
      have := hb1 k
      rw [abs_of_nonpos (by omega)]
      exact ⟨by change b k ≤ _; omega, by change _ ≤ b k ^ 2; omega⟩
  choose Ep p1 p2 using hp
  choose Em m1 m2 using hm
  obtain ⟨Ef, f1, V, v1, v2, v3, f2⟩ := H₂ (n := n) (k := K) (H := H) hn hnH hnH2
  obtain ⟨Ec, c1, c2⟩ := H₃ (n := n) (H := H) hn hnH
  have hpow : (1:ℝ) ≤ 2 ^ K := one_le_pow₀ (by norm_num)
  refine ⟨(⋃ k ∈ Finset.range K, (Ep k ∪ Em k)) ∪ (Ef ∪ Ec), ?_, fun X => 2 * V X,
    fun X => by have := v1 X; positivity, v2.const_mul 2, ?_, ?_⟩
  · have q1 : (sampleLaw f n).real (⋃ k ∈ Finset.range K, (Ep k ∪ Em k)) ≤
        2 * K₁ * 2 ^ K / n ^ 4 := by
      calc _ ≤ ∑ k ∈ Finset.range K, (sampleLaw f n).real (Ep k ∪ Em k) :=
            measureReal_biUnion_finset_le _ _
        _ ≤ ∑ k ∈ Finset.range K, 2 * K₁ / n ^ 4 * 2 ^ k := Finset.sum_le_sum fun k _ => by
            refine (measureReal_union_le _ _).trans ((add_le_add (p1 k) (m1 k)).trans
              (le_of_eq ?_))
            ring
        _ ≤ 2 * K₁ / n ^ 4 * 2 ^ K := by
            rw [← Finset.mul_sum]; gcongr; exact sum_two_pow K
        _ = _ := by ring
    have q2 : K₃ / (n:ℝ) ^ 4 ≤ K₃ * 2 ^ K / n ^ 4 := by
      gcongr; exact le_mul_of_one_le_right hK₃ hpow
    refine (measureReal_union_le _ _).trans ((add_le_add q1 (measureReal_union_le _ _)).trans ?_)
    refine (add_le_add_right (add_le_add f1 (c1.trans q2)) _).trans ?_
    rw [← add_div, ← add_div]
    gcongr
    have : 0 ≤ (K₂ + 1344 * B + 14) * (2:ℝ) ^ K := by positivity
    nlinarith
  · rw [integral_const_mul]
    calc _ ≤ 2 * (K₂ / 2 ^ K) := by gcongr
      _ = 2 * K₂ / 2 ^ K := by ring
      _ ≤ _ := by gcongr; linarith
  · intro X hX h a h1 h2
    have hh : 0 < h := hH.trans_le h1
    simp only [mem_union, mem_iUnion, not_or, not_exists] at hX
    obtain ⟨x1, x2, x3⟩ := hX
    obtain ⟨k₀, N, hN, a1, a2, hW⟩ := exists_block hh a X (b K)
    refine (gap_le hf.toDensity hh (by omega) X hW).trans ?_
    rw [gainOn_shift hh]
    set a' := a + k₀ * h
    have a3 : a' ≤ 1 := a2.trans h2
    have hbK := hb1 K
    rw [gainOn_split (v := -(b K)) (neg_le_neg hN) (by omega),
      gainOn_split (u := -(b K)) (v := b K) (by omega) hN,
      gainOn_shells hbm (by have := hb1 0; omega) K, hb0]
    have t1 := f2 X x2 h a' h1 h2 a1 a3 (-N) (-(b K)) fun j hj => by
      obtain ⟨j1, j2⟩ := Finset.mem_Ico.mp hj
      rw [abs_of_nonpos (by omega)]
      change b K ≤ _; omega
    have t2 := f2 X x2 h a' h1 h2 a1 a3 (b K) N fun j hj => by
      obtain ⟨j1, j2⟩ := Finset.mem_Ico.mp hj
      rw [abs_of_nonneg (by omega)]
      exact j1
    have t3 := c2 X x3 h a' h1 h2 a1 a3
    set Lp := (2 ^ K * log n) ^ (1/6 : ℝ)
    have hLp : 1 ≤ Lp := one_le_rpow (one_le_mul_of_one_le_of_one_le hpow hL1) (by norm_num)
    have t4 : ∑ k ∈ Finset.range K, (gainOn f h a' X (Finset.Ico (b k) (b (k + 1))) +
        gainOn f h a' X (Finset.Ico (-(b (k + 1))) (-(b k)))) ≤
        320 * (B * √(log n)) / (n * √h) + 1344 * (B * log n * Lp) / n +
          12 * 2 ^ K / (n ^ 3 * h) := by
      have u1 : ∀ k ∈ Finset.range K, gainOn f h a' X (Finset.Ico (b k) (b (k + 1))) +
          gainOn f h a' X (Finset.Ico (-(b (k + 1))) (-(b k))) ≤
          budget f f' n (n ^ 2 ^ k) * (320 * √(log n) / (n * √h) + 1344 * (log n * Lp) / n) +
            12 / (n ^ 3 * h) * 2 ^ k := by
        intro k hk
        have w1 := p2 k X (x1 k hk).1 h a' h1 h2 a1 a3
        have w2 := m2 k X (x1 k hk).2 h a' h1 h2 a1 a3
        have w0 := (budget_props hf.toDensity (by omega : 3 ≤ n) (n ^ 2 ^ k)).1
        have w3 : (2 ^ k * log n) ^ (1/6 : ℝ) ≤ Lp := by
          simp only [Lp]
          gcongr
          · norm_num
          · exact (Finset.mem_range.mp hk).le
        have w4 : 672 * (budget f f' n (n ^ 2 ^ k) * log n * (2 ^ k * log n) ^ (1/6 : ℝ)) / n ≤
            672 * (budget f f' n (n ^ 2 ^ k) * log n * Lp) / n := by gcongr
        refine (add_le_add (w1.trans (add_le_add_left (add_le_add_right w4 _) _))
          (w2.trans (add_le_add_left (add_le_add_right w4 _) _))).trans (le_of_eq ?_)
        ring
      refine (Finset.sum_le_sum u1).trans ?_
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
      calc _ ≤ B * (320 * √(log n) / (n * √h) + 1344 * (log n * Lp) / n) +
            12 / (n ^ 3 * h) * 2 ^ K := by gcongr; exact sum_two_pow K
        _ = _ := by ring
    refine (add_le_add t1 (add_le_add (add_le_add t3 t4) t2)).trans ?_
    set D := (n:ℝ) * √h
    have hD : 0 < D := by positivity
    have z1 : 0 ≤ √(log n) / D := by positivity
    have z2 : 0 ≤ log n * Lp / n := by positivity
    have z3 : 0 ≤ 2 ^ K / ((n:ℝ) ^ 3 * h) := by positivity
    have z4 : K₃ * log n / n ≤ K₃ * (log n * Lp / n) := by
      rw [mul_div_assoc]; gcongr; exact le_mul_of_one_le_right hL.le hLp
    have z5 : 2 / ((n:ℝ) ^ 3 * h) ≤ 2 * (2 ^ K / ((n:ℝ) ^ 3 * h)) := by
      rw [← mul_div_assoc]; gcongr; linarith
    have y1 := mul_nonneg (show 0 ≤ 2 * K₁ + 1024 * B + 14 by positivity) z1
    have y2 := mul_nonneg (show 0 ≤ 2 * K₁ + 14 by positivity) z2
    have y3 := mul_nonneg (show 0 ≤ 2 * K₁ + K₃ + 1344 * B by positivity) z3
    have e1 (c : ℝ) : c * √(log n) / D = c * (√(log n) / D) := mul_div_assoc _ _ _
    have e2 (c : ℝ) : c * (log n * Lp) / n = c * (log n * Lp / n) := mul_div_assoc _ _ _
    have e3 (c : ℝ) : c * 2 ^ K / ((n:ℝ) ^ 3 * h) = c * (2 ^ K / ((n:ℝ) ^ 3 * h)) :=
      mul_div_assoc _ _ _
    have e4 : 320 * (B * √(log n)) / D = 320 * B * (√(log n) / D) := by ring
    have e5 : 1344 * (B * log n * Lp) / n = 1344 * B * (log n * Lp / n) := by ring
    rw [e1, e1, e1, e2, e2, e3, e3, e3, e4, e5]
    linarith

end OracleCount.RegularSecond
