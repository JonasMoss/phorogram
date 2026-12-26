module

public import RegularSecond.Noise.PhiGauss
public import RegularSecond.Select.Mean

/-! # Nearby partial sums give nearby forms -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Noise

variable {f f' : ℝ → ℝ} {K n m M r : ℕ} {a : ℕ → ℝ} {v d : ℝ} {H H' : ℕ → ℝ}

theorem coef_row (ha : ∀ l, K < l → a l = 0) (m i : ℕ) :
    ∑ j ∈ Finset.range m, |coef K a m i j| ≤ coefB K a * (2 * K + 1) := by
  have hB := coefB_nonneg K a
  have h1 : ∀ j ∈ Finset.range m, |coef K a m i j| ≤
      if j ∈ Finset.Ico (i - K) (i + K + 1) then coefB K a else 0 := by
    intro j _
    split_ifs with h
    · exact coef_le ha _ _ _
    · rw [coef_far ha, abs_zero]
      by_contra hc
      exact h (Finset.mem_Ico.mpr (by simp only [lag] at hc; omega))
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ hB
  have h2 := Finset.card_le_card (show Finset.filter (fun j => j ∈ Finset.Ico (i - K) (i + K + 1))
    (Finset.range m) ⊆ Finset.Ico (i - K) (i + K + 1) from fun k hk => (Finset.mem_filter.mp hk).2)
  rw [Nat.card_Ico] at h2
  exact_mod_cast h2.trans (by omega)

theorem band_diff (ha : ∀ l, K < l → a l = 0) (hd : 0 ≤ d) {x x' : ℕ → ℝ}
    (h : ∀ j, |x j - x' j| ≤ d) : |bandForm K a n m x - bandForm K a n m x'| ≤
      m / n ^ 2 * (coefB K a * (2 * K + 1) * (2 * d * ∑ j ∈ Finset.range m, |x' j| + m * d ^ 2)) := by
  set R := coefB K a * (2 * K + 1)
  rw [bandForm, bandForm, ← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  simp only [← Finset.sum_sub_distrib]
  let g (i j : ℕ) := |coef K a m i j| * (d * |x' j| + d * |x' i| + d ^ 2)
  have h1 (i j : ℕ) : |coef K a m i j * x i * x j - coef K a m i j * x' i * x' j| ≤ g i j := by
    have e : coef K a m i j * x i * x j - coef K a m i j * x' i * x' j = coef K a m i j *
        ((x i - x' i) * x' j + (x j - x' j) * x' i + (x i - x' i) * (x j - x' j)) := by ring
    rw [e, abs_mul]
    refine mul_le_mul_of_nonneg_left ((abs_add_three _ _ _).trans ?_) (abs_nonneg _)
    rw [abs_mul, abs_mul, abs_mul, pow_two]
    gcongr <;> exact h _
  have hrow := coef_row (m := m) ha
  have hcol (j : ℕ) : ∑ i ∈ Finset.range m, |coef K a m i j| ≤ R := by
    simp only [coef_symm K a m _ j]; exact hrow j
  have s1 : ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, |coef K a m i j| * (d * |x' j|) ≤
      R * (d * ∑ j ∈ Finset.range m, |x' j|) := by
    rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hcol j) (by positivity)
  have s2 : ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, |coef K a m i j| * (d * |x' i|) ≤
      R * (d * ∑ j ∈ Finset.range m, |x' j|) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hrow i) (by positivity)
  have s3 : ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, |coef K a m i j| * d ^ 2 ≤
      m * (R * d ^ 2) := by
    refine (Finset.sum_le_sum fun i _ => ?_).trans_eq (by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hrow i) (sq_nonneg _)
  calc _ ≤ ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, g i j :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ =>
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => h1 i j))
    _ = _ + _ + _ := by simp only [g, mul_add, Finset.sum_add_distrib]
    _ ≤ _ := add_le_add_three s1 s2 s3
    _ = _ := by ring

/-- Summation by parts. -/
theorem parts (p e : ℕ → ℝ) (m : ℕ) : ∑ j ∈ Finset.range (m + 1), p j * (e (j + 1) - e j) =
    p m * e (m + 1) - p 0 * e 0 - ∑ j ∈ Finset.range m, (p (j + 1) - p j) * e (j + 1) := by
  induction m with
  | zero => simp; ring
  | succ m ih => rw [Finset.sum_range_succ, ih, Finset.sum_range_succ _ m]; ring

theorem lin_diff (hf : UnitDensity f f') : ∃ C : ℝ, 0 ≤ C ∧ ∀ {n m r : ℕ} {H H' : ℕ → ℝ} {d : ℝ},
    0 < m → 0 ≤ d → (∀ k, |H k - H' k| ≤ d) →
    |linPart f n m (inc H r) - linPart f n m (inc H' r)| ≤ C * d / n := by
  obtain ⟨F, hF, hb⟩ := hf.bounded
  obtain ⟨s, C, hs, hp⟩ := hf.slopeData
  have hsum : ∃ C' : ℝ, 0 ≤ C' ∧ ∀ m : ℕ, ∑ j ∈ Finset.range m,
      |pr f (m + 1) (j + 1) - pr f (m + 1) j| ≤ C' / (m + 1 : ℕ) := by
    have hA := hs.energy_nonneg
    set C1 := (1:ℝ) ^ 2 * (slopeEnergy f' + C) + 2 * C * 1 ^ 3 + 4 * 1 ^ 3 * (slopeEnergy f' + C)
    have hC1 : 0 ≤ C1 := by have := hs.pos; positivity
    refine ⟨√(slopeEnergy f' + C1), sqrt_nonneg _, fun m => ?_⟩
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    have hm' : (1:ℝ) ≤ (m + 1 : ℕ) := by exact_mod_cast m.succ_pos
    have h1 := hs.lagEnergy_le hp (m := m + 1) m.succ_pos (l := 1) (by omega)
    rw [Nat.cast_one] at h1
    have h2 : (1:ℝ) ≤ √((m + 1 : ℕ):ℝ) := one_le_sqrt.mpr hm'
    have h3 : ((m + 1 : ℕ):ℝ) * lagEnergy f (m + 1) 1 ≤ (slopeEnergy f' + C1) / ((m + 1 : ℕ):ℝ) ^ 2 := by
      have h4 : C1 / (((m + 1 : ℕ):ℝ) ^ 2 * √((m + 1 : ℕ):ℝ)) ≤ C1 / ((m + 1 : ℕ):ℝ) ^ 2 := by
        gcongr; nlinarith [sq_nonneg ((m + 1 : ℕ):ℝ)]
      have h5 := (abs_le.mp h1).2
      rw [add_div]
      have h6 : (1:ℝ) ^ 2 * slopeEnergy f' / ((m + 1 : ℕ):ℝ) ^ 2 =
        slopeEnergy f' / ((m + 1 : ℕ):ℝ) ^ 2 := by rw [one_pow, one_mul]
      rw [h6] at h5
      linarith [h5.trans h4]
    have h7 := sq_sum_le_card_mul_sum_sq (s := Finset.range m)
      (f := fun j => |pr f (m + 1) (j + 1) - pr f (m + 1) j|)
    simp only [sq_abs, Finset.card_range] at h7
    have h8 : (m:ℝ) * ∑ j ∈ Finset.range m, (pr f (m + 1) (j + 1) - pr f (m + 1) j) ^ 2 ≤
        ((m + 1 : ℕ):ℝ) * lagEnergy f (m + 1) 1 := by
      rw [lagEnergy, Nat.add_sub_cancel]
      gcongr
      omega
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [div_pow, sq_sqrt (by positivity)]
    exact h7.trans (h8.trans h3)
  obtain ⟨C', hC', hsum⟩ := hsum
  refine ⟨2 * F + C', by positivity, fun {n m r H H' d} hm hd h => ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  have hm' : (0:ℝ) < (m + 1 : ℕ) := by positivity
  set e : ℕ → ℝ := fun j => H (j * r) - H' (j * r)
  have he (j) : |e j| ≤ d := h _
  have e1 : linPart f n (m + 1) (inc H r) - linPart f n (m + 1) (inc H' r) =
      (m + 1 : ℕ) / n * ∑ j ∈ Finset.range (m + 1), pr f (m + 1) j * (e (j + 1) - e j) := by
    rw [linPart, linPart, ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by simp only [inc, e]; ring
  have hpr (j) : |pr f (m + 1) j| ≤ F / (m + 1 : ℕ) := by
    rw [abs_of_nonneg (hf.pr_nonneg _ _)]; exact hf.pr_le m.succ_pos hb j
  have e2 : |∑ j ∈ Finset.range (m + 1), pr f (m + 1) j * (e (j + 1) - e j)| ≤
      (2 * F + C') / (m + 1 : ℕ) * d := by
    rw [parts]
    have a1 : |pr f (m + 1) m * e (m + 1)| ≤ F / (m + 1 : ℕ) * d := by
      rw [abs_mul]; exact mul_le_mul (hpr _) (he _) (abs_nonneg _) (by positivity)
    have a2 : |pr f (m + 1) 0 * e 0| ≤ F / (m + 1 : ℕ) * d := by
      rw [abs_mul]; exact mul_le_mul (hpr _) (he _) (abs_nonneg _) (by positivity)
    have a3 : |∑ j ∈ Finset.range m, (pr f (m + 1) (j + 1) - pr f (m + 1) j) * e (j + 1)| ≤
        C' / (m + 1 : ℕ) * d := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans ?_
        (mul_le_mul_of_nonneg_right (hsum m) hd))
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun j _ => by rw [abs_mul]; gcongr; exact he _
    refine (abs_sub _ _).trans ((add_le_add_left (abs_sub _ _) _).trans ?_)
    calc _ ≤ F / (m + 1 : ℕ) * d + F / (m + 1 : ℕ) * d + C' / (m + 1 : ℕ) * d := by gcongr
      _ = _ := by ring
  rw [e1, abs_mul, abs_of_nonneg (by positivity)]
  calc _ ≤ (m + 1 : ℕ) / (n:ℝ) * ((2 * F + C') / (m + 1 : ℕ) * d) := by gcongr
    _ = _ := by field_simp

theorem bandForm_loss (n m : ℕ) (x : ℕ → ℝ) :
    bandForm 0 lossWeights n m x = m / n ^ 2 * ∑ j ∈ Finset.range m, x j ^ 2 := by
  rw [bandForm]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  have h (j : ℕ) : coef 0 lossWeights m i j * x i * x j = if i = j then x i ^ 2 else 0 := by
    unfold coef
    split_ifs with h
    · subst h; rw [lagTotal_loss]; simp; ring
    · rw [lossWeights, ite_eq_right (by simp only [lag]; omega)]; ring
  simp only [h, Finset.sum_ite_eq, hi, ite_true]

theorem bandMean_loss (hf : UnitDensity f f') (hm : 0 < m) : bandMean 0 lossWeights f n m ≤ m / n := by
  have h : ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, coef 0 lossWeights m i j *
      ((if i = j then pr f m i else 0) - pr f m i * pr f m j) ≤ ∑ i ∈ Finset.range m, pr f m i := by
    refine Finset.sum_le_sum fun i hi => ?_
    have h (j : ℕ) : coef 0 lossWeights m i j * ((if i = j then pr f m i else 0) -
        pr f m i * pr f m j) = if i = j then pr f m i - pr f m i ^ 2 else 0 := by
      unfold coef
      split_ifs with h
      · subst h; rw [lagTotal_loss]; simp; ring
      · rw [lossWeights, ite_eq_right (by simp only [lag]; omega)]; ring
    simp only [h, Finset.sum_ite_eq, hi, ite_true]
    linarith [sq_nonneg (pr f m i)]
  rw [hf.sum_pr hm] at h
  calc _ ≤ (m:ℝ) / n * 1 := by unfold bandMean; gcongr
    _ = _ := mul_one _

/-- **Partial sums within d give forms that are close.** -/
theorem phi_diff (hf : UnitDensity f f') (ha : ∀ l, K < l → a l = 0) (v : ℝ) : ∃ C : ℝ, 0 < C ∧
    ∀ {n M m : ℕ} {H H' : ℕ → ℝ} {d : ℝ}, 0 < n → 0 < m → 0 < M → 0 ≤ d → (∀ k, |H k - H' k| ≤ d) →
    |Phi K a v f n M m H - Phi K a v f n M m H'| ≤ C * (d / n + d * (m / n) *
      √(m / n + |Phi 0 lossWeights 0 f n M m H'|) + d ^ 2 * (m / n) ^ 2) := by
  obtain ⟨C, hC, hlin⟩ := lin_diff hf
  set R := coefB K a * (2 * K + 1)
  have hR : 0 ≤ R := mul_nonneg (coefB_nonneg K a) (by positivity)
  refine ⟨4 * R + 2 * |v| * C + 1, by positivity, fun {n M m H H' d} hn hm hM hd h => ?_⟩
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hi (r j) : |inc H r j - inc H' r j| ≤ 2 * d := by
    have e : inc H r j - inc H' r j = (H ((j + 1) * r) - H' ((j + 1) * r)) -
      (H (j * r) - H' (j * r)) := by simp only [inc]; ring
    rw [e]
    exact (abs_sub _ _).trans (by linarith [h ((j + 1) * r), h (j * r)])
  set x := inc H' (M / m)
  set Q := ∑ j ∈ Finset.range m, x j ^ 2
  have hq : m / n ^ 2 * Q ≤ m / n + |Phi 0 lossWeights 0 f n M m H'| := by
    have h1 : Phi 0 lossWeights 0 f n M m H' = m / n ^ 2 * Q - bandMean 0 lossWeights f n m := by
      rw [Phi, bandForm_loss, zero_mul, add_zero]
    have h2 := bandMean_loss (n := n) hf hm
    linarith [le_abs_self (Phi 0 lossWeights 0 f n M m H')]
  have hs : m / n ^ 2 * ∑ j ∈ Finset.range m, |x j| ≤
      m / n * √(m / n + |Phi 0 lossWeights 0 f n M m H'|) := by
    have h1 := sq_sum_le_card_mul_sum_sq (s := Finset.range m) (f := fun j => |x j|)
    simp only [sq_abs, Finset.card_range] at h1
    have h2 : (1 / (n:ℝ) * ∑ j ∈ Finset.range m, |x j|) ^ 2 ≤ m / n ^ 2 * Q := by
      rw [mul_pow]
      calc _ ≤ (1 / (n:ℝ)) ^ 2 * (m * Q) := by gcongr
        _ = _ := by ring
    have h3 := abs_le_sqrt (h2.trans hq)
    calc _ = m / n * (1 / (n:ℝ) * ∑ j ∈ Finset.range m, |x j|) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left ((le_abs_self _).trans h3) (by positivity)
  have b1 := band_diff (n := n) (m := m) ha (by positivity) (hi (M / m))
  have b2 := hlin (n := n) (r := M / m) hm hd h
  have b3 := hlin (n := n) (r := 1) hM hd h
  set l1 := linPart f n m (inc H (M / m)) - linPart f n m (inc H' (M / m))
  set l2 := linPart f n M (inc H 1) - linPart f n M (inc H' 1)
  have e : Phi K a v f n M m H - Phi K a v f n M m H' =
      (bandForm K a n m (inc H (M / m)) - bandForm K a n m x) + v * (l1 - l2) := by
    simp only [Phi, l1, l2, x]; ring
  have b4 : |v * (l1 - l2)| ≤ 2 * |v| * C * (d / n) := by
    rw [abs_mul]
    calc _ ≤ |v| * (C * d / n + C * d / n) := by gcongr; exact (abs_sub _ _).trans (add_le_add b2 b3)
      _ = _ := by ring
  set S := √(m / n + |Phi 0 lossWeights 0 f n M m H'|)
  have hS : 0 ≤ S := sqrt_nonneg _
  have b5 : |bandForm K a n m (inc H (M / m)) - bandForm K a n m x| ≤
      4 * R * (d * (m / n) * S) + 4 * R * (d ^ 2 * (m / n) ^ 2) := by
    refine b1.trans ?_
    calc _ = 4 * R * d * (m / n ^ 2 * ∑ j ∈ Finset.range m, |x j|) +
          4 * R * (d ^ 2 * (m / n) ^ 2) := by simp only [x, R]; ring
      _ ≤ 4 * R * d * (m / n * S) + 4 * R * (d ^ 2 * (m / n) ^ 2) := by gcongr
      _ = _ := by ring
  have t1 : 0 ≤ d / n := by positivity
  have t2 : 0 ≤ d * (m / n) * S := by positivity
  have t3 : 0 ≤ d ^ 2 * (m / n) ^ 2 := by positivity
  have t4 : 0 ≤ 2 * |v| * C := by positivity
  rw [e]
  refine (abs_add_le _ _).trans ((add_le_add b5 b4).trans ?_)
  nlinarith [mul_nonneg hR t1, mul_nonneg t4 t2, mul_nonneg t4 t3]

end OracleCount.RegularSecond.Noise
