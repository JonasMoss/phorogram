module

public import FreeCuts.ToUniform

/-!
# Enough observations in all intervals at once

`cdf_deviation` is a uniform bound for the empirical distribution function, by Hoeffding's
inequality at the quantiles of order `j / N` and monotonicity between them. `count_intervals`:
with high probability all intervals in [0,1] of length at least `a` hold at least `3/4` of the
expected number of observations.
-/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace Rigid
open FreeCuts

variable {n : ℕ} {f : ℝ → ℝ} {X : Fin n → ℝ}

/-- **Hoeffding** for the number of observations in a set. -/
theorem hoeffding_count (μ : Measure ℝ) [IsProbabilityMeasure μ] {S : Set ℝ}
    (hS : MeasurableSet S) (n : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    (Measure.pi fun _ : Fin n => μ).real
      {X | n * (μ.real S + ε) ≤ ∑ i, S.indicator (fun _ => (1 : ℝ)) (X i)} ≤
        Real.exp (-2 * n * ε ^ 2) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  let φ : ℝ → ℝ := fun x => S.indicator (fun _ => (1 : ℝ)) x - μ.real S
  have hm : Measurable (S.indicator fun _ => (1 : ℝ)) := measurable_const.indicator hS
  have hi : ∫ x, S.indicator (fun _ => (1 : ℝ)) x ∂μ = μ.real S := by
    rw [integral_indicator hS]; simp
  have h1 := ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc (μ := μ) (a := 0) (b := 1)
    hm.aemeasurable (Eventually.of_forall fun x => by
      by_cases h : x ∈ S <;> simp [h])
  rw [hi] at h1
  have h2 (i : Fin n) : ProbabilityTheory.HasSubgaussianMGF (fun X : Fin n → ℝ => φ (X i))
      ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2) (Measure.pi fun _ : Fin n => μ) := by
    have hp := measurePreserving_eval (fun _ : Fin n => μ) i
    exact ProbabilityTheory.HasSubgaussianMGF.of_map (X := φ) hp.measurable.aemeasurable
      (by rw [hp.map_eq]; exact h1)
  have h3 := ProbabilityTheory.iIndepFun_pi (μ := fun _ : Fin n => μ) (X := fun _ => φ)
    fun _ => (hm.sub_const _).aemeasurable
  have h4 := ProbabilityTheory.HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun h3
    (s := Finset.univ) (fun i _ => h2 i) (ε := n * ε) (by positivity)
  have e1 : {X : Fin n → ℝ | n * (μ.real S + ε) ≤ ∑ i, S.indicator (fun _ => (1 : ℝ)) (X i)} =
      {X | n * ε ≤ ∑ i, φ (X i)} := by
    ext X
    simp only [mem_ofPred_eq, φ, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_add, le_sub_iff_add_le']
  rw [e1]
  refine h4.trans_eq ?_
  congr 1
  have e2 : ((∑ _i : Fin n, (‖(1 : ℝ) - 0‖₊ / 2) ^ 2 : NNReal) : ℝ) = n / 4 := by
    simp; ring
  rw [e2]
  field_simp
  ring

theorem sum_Iio (X : Fin n → ℝ) (t : ℝ) :
    ∑ i, (Iio t).indicator (fun _ => (1 : ℝ)) (X i) = below X t := by
  simp [below, indicator_apply]

theorem sum_Ici (X : Fin n → ℝ) (t : ℝ) :
    ∑ i, (Ici t).indicator (fun _ => (1 : ℝ)) (X i) = n - below X t := by
  rw [← sum_Iio, eq_sub_iff_add_eq, ← Finset.sum_add_distrib]
  have (i : Fin n) : (Ici t).indicator (fun _ => (1 : ℝ)) (X i) +
      (Iio t).indicator (fun _ => (1 : ℝ)) (X i) = 1 := by
    rcases lt_or_ge (X i) t with h | h
    · simp [h, not_le.2 h]
    · simp [h, not_lt.2 h]
  simp [this]

theorem law_real_Iio (hf : IsDensity f) {t : ℝ} (ht : 0 ≤ t) : (law f).real (Iio t) = cdf f t := by
  have hp := law_prob hf
  have : law f (Iio t) = law f (Iic t) := by
    refine measure_congr (Iio_ae_eq_Iic' ?_)
    exact (withDensity_absolutelyContinuous volume _) (by simp)
  have h0 : 0 ≤ cdf f t := cdf_zero (f := f) ▸ cdf_mono hf ht
  rw [measureReal_def, this, law_Iic hf t ht, ENNReal.toReal_ofReal h0]

/-- The empirical distribution function at one place, both sides. -/
theorem below_deviation (hf : IsDensity f) (n : ℕ) {t ε : ℝ} (ht : 0 ≤ t) (hε : 0 ≤ ε) :
    (sampleLaw f n).real {X | ¬ (n * (cdf f t - ε) < below X t ∧ below X t < n * (cdf f t + ε))} ≤
      2 * Real.exp (-2 * n * ε ^ 2) := by
  have hp := law_prob hf
  have hF := law_real_Iio hf ht
  have h1 := hoeffding_count (law f) (measurableSet_Iio (a := t)) n hε
  have h2 := hoeffding_count (law f) (measurableSet_Ici (a := t)) n hε
  have hc : (law f).real (Ici t) = 1 - cdf f t := by
    rw [← compl_Iio, probReal_compl_eq_one_sub measurableSet_Iio, hF]
  simp only [sum_Iio, hF] at h1
  simp only [sum_Ici, hc] at h2
  have hs : IsProbabilityMeasure (sampleLaw f n) := by
    change IsProbabilityMeasure (Measure.pi fun _ : Fin n => law f); infer_instance
  change (sampleLaw f n).real _ ≤ _ at h1
  change (sampleLaw f n).real _ ≤ _ at h2
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
    ((add_le_add h1 h2).trans_eq (two_mul _).symm))
  intro X hX
  simp only [mem_ofPred_eq, not_and_or, not_lt] at hX
  rcases hX with h | h
  · right; simp only [mem_ofPred_eq]; linarith
  · left; exact h

/-- **Uniform bound for the empirical distribution function.** The grid has `N + 1` quantiles. -/
theorem cdf_deviation (hf : IsDensity f) (n : ℕ) {N : ℕ} (hN : 0 < N) {ε : ℝ} (hε : 0 ≤ ε) :
    (sampleLaw f n).real {X | ¬ ∀ t ∈ Icc (0 : ℝ) 1,
      (upto X t : ℝ) ≤ n * (cdf f t + 1 / N + ε) ∧ n * (cdf f t - 1 / N - ε) ≤ below X t} ≤
      2 * (N + 1) * Real.exp (-2 * n * ε ^ 2) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hp := law_prob hf
  have hs : IsProbabilityMeasure (sampleLaw f n) := by
    change IsProbabilityMeasure (Measure.pi fun _ : Fin n => law f); infer_instance
  have hq (j : Fin (N + 1)) : ∃ u ∈ Icc (0 : ℝ) 1, cdf f u = j / N := by
    refine intermediate_value_Icc zero_le_one (continuous_cdf hf).continuousOn ⟨?_, ?_⟩
    · change cdf f 0 ≤ _; rw [cdf_zero]; positivity
    · change _ ≤ cdf f 1; rw [cdf_one hf, div_le_one hN']
      exact_mod_cast Nat.lt_succ_iff.1 j.2
  choose u hu hFu using hq
  let B (j : Fin (N + 1)) : Set (Fin n → ℝ) := {X | ¬ (n * (cdf f (u j) - ε) < below X (u j) ∧
    below X (u j) < n * (cdf f (u j) + ε))}
  have hB (j) : (sampleLaw f n).real (B j) ≤ 2 * Real.exp (-2 * n * ε ^ 2) :=
    below_deviation hf n (hu j).1 hε
  have hsub : {X : Fin n → ℝ | ¬ ∀ t ∈ Icc (0 : ℝ) 1,
      (upto X t : ℝ) ≤ n * (cdf f t + 1 / N + ε) ∧ n * (cdf f t - 1 / N - ε) ≤ below X t} ⊆
      ⋃ j, B j := by
    intro X hX
    by_contra hne
    refine hX fun t ht => ?_
    simp only [B, mem_iUnion, mem_ofPred_eq, not_exists, not_not] at hne
    have F0 : 0 ≤ cdf f t := cdf_zero (f := f) ▸ cdf_mono hf ht.1
    have F1 : cdf f t ≤ 1 := cdf_one hf ▸ cdf_mono hf ht.2
    have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have i0 : 0 < 1 / (N : ℝ) := by positivity
    constructor
    · -- the next quantile on the right
      by_cases hj : ⌊N * cdf f t⌋₊ + 1 ≤ N
      · let j : Fin (N + 1) := ⟨⌊N * cdf f t⌋₊ + 1, by omega⟩
        have e : cdf f (u j) = (⌊N * cdf f t⌋₊ + 1) / N := by rw [hFu]; simp [j]
        have a1 : cdf f t < cdf f (u j) := by
          rw [e, lt_div_iff₀ hN', mul_comm]; exact Nat.lt_floor_add_one _
        have a2 : cdf f (u j) ≤ cdf f t + 1 / N := by
          rw [e, add_div]; gcongr; rw [div_le_iff₀ hN', mul_comm]
          exact Nat.floor_le (by positivity)
        have a3 : t < u j := lt_of_not_ge fun h => a1.not_ge (cdf_mono hf h)
        calc (upto X t : ℝ) ≤ below X (u j) := by exact_mod_cast upto_le_below X a3
          _ ≤ n * (cdf f (u j) + ε) := (hne j).2.le
          _ ≤ _ := by gcongr
      · have a1 : (N : ℝ) ≤ N * cdf f t :=
          (Nat.cast_le.2 (by omega : N ≤ ⌊N * cdf f t⌋₊)).trans (Nat.floor_le (by positivity))
        have a2 : 1 ≤ cdf f t := le_of_mul_le_mul_left (by linarith) hN'
        calc (upto X t : ℝ) ≤ n * 1 := by rw [mul_one]; exact_mod_cast upto_le X t
          _ ≤ _ := by gcongr; linarith
    · -- the next quantile on the left
      rcases F0.eq_or_lt with h0 | h0
      · rw [← h0]
        exact (mul_nonpos_of_nonneg_of_nonpos n0 (by linarith)).trans (Nat.cast_nonneg _)
      · have b0 : 0 < N * cdf f t := by positivity
        have b1 : 0 < ⌈N * cdf f t⌉₊ := Nat.ceil_pos.2 b0
        have b2 : ⌈N * cdf f t⌉₊ ≤ N := Nat.ceil_le.2 (by nlinarith)
        let j : Fin (N + 1) := ⟨⌈N * cdf f t⌉₊ - 1, by omega⟩
        have e : cdf f (u j) = (⌈N * cdf f t⌉₊ - 1) / N := by
          rw [hFu]; simp [j, Nat.cast_sub (Nat.succ_le_of_lt b1)]
        have a1 : cdf f (u j) < cdf f t := by
          rw [e, div_lt_iff₀ hN']
          linarith [Nat.ceil_lt_add_one b0.le]
        have a2 : cdf f t - 1 / N ≤ cdf f (u j) := by
          rw [e, sub_div]; gcongr; rw [le_div_iff₀ hN', mul_comm]; exact Nat.le_ceil _
        have a3 : u j < t := lt_of_not_ge fun h => a1.not_ge (cdf_mono hf h)
        calc n * (cdf f t - 1 / N - ε) ≤ n * (cdf f (u j) - ε) := by gcongr
          _ ≤ below X (u j) := (hne j).1.le
          _ ≤ _ := by exact_mod_cast below_mono X a3.le
  calc _ ≤ (sampleLaw f n).real (⋃ j, B j) := measureReal_mono hsub
    _ ≤ ∑ j, (sampleLaw f n).real (B j) := measureReal_iUnion_fintype_le _
    _ ≤ ∑ _j : Fin (N + 1), 2 * Real.exp (-2 * n * ε ^ 2) := Finset.sum_le_sum fun j _ => hB j
    _ = _ := by simp; ring

/-- **Enough observations in all intervals at once.** If `f ≥ m` on [0,1], then up to the
probability on the right all intervals in [0,1] of length at least `a` have at least `3/4` of the
expected number of observations in their interior. -/
theorem count_intervals (hf : IsDensity f) (n : ℕ) {m a : ℝ} (hm : 0 < m) (ha : 0 < a)
    (hfm : ∀ x ∈ Icc (0 : ℝ) 1, m ≤ f x) :
    (sampleLaw f n).real {X | ¬ ∀ x y : ℝ, 0 ≤ x → x + a ≤ y → y ≤ 1 →
      3 / 4 * (n * ∫ t in x..y, f t) ≤ (below X y : ℝ) - upto X x} ≤
      (32 / (m * a) + 4) * Real.exp (-(n * (m * a) ^ 2 / 128)) := by
  have hma : 0 < m * a := by positivity
  set N := ⌈16 / (m * a)⌉₊ with hNd
  have hN : 0 < N := Nat.ceil_pos.2 (by positivity)
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hN1 : 1 / (N : ℝ) ≤ m * a / 16 := by
    rw [div_le_iff₀ hN']
    have := Nat.le_ceil (16 / (m * a))
    rw [div_le_iff₀ hma] at this
    rw [← hNd] at this; linarith
  have hN2 : (N : ℝ) ≤ 16 / (m * a) + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hp := law_prob hf
  have hs : IsProbabilityMeasure (sampleLaw f n) := by
    change IsProbabilityMeasure (Measure.pi fun _ : Fin n => law f); infer_instance
  have h := cdf_deviation hf n hN (ε := m * a / 16) (by positivity)
  have hb : 2 * ((N : ℝ) + 1) * Real.exp (-2 * n * (m * a / 16) ^ 2) ≤
      (32 / (m * a) + 4) * Real.exp (-(n * (m * a) ^ 2 / 128)) := by
    have e : -2 * n * (m * a / 16) ^ 2 = -(n * (m * a) ^ 2 / 128) := by ring
    rw [e]; gcongr
    have : 32 / (m * a) = 2 * (16 / (m * a)) := by ring
    linarith
  refine (measureReal_mono fun X hX => ?_).trans (h.trans hb)
  by_contra hne
  simp only [mem_ofPred_eq, not_not] at hne
  refine hX fun x y hx hxy hy => ?_
  replace hX := hne
  have h1 := (hX x ⟨hx, by linarith⟩).1
  have h2 := (hX y ⟨by linarith, hy⟩).2
  have e : ∫ t in x..y, f t = cdf f y - cdf f x := integral_eq_cdf hf x y
  have hl : m * a ≤ ∫ t in x..y, f t := by
    calc m * a ≤ ∫ _t in x..y, m := by
          rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]; gcongr; linarith
      _ ≤ _ := intervalIntegral.integral_mono_on (by linarith) (by simp)
          hf.integrable.intervalIntegrable fun t ht => hfm t ⟨hx.trans ht.1, ht.2.trans hy⟩
  have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have k : (n : ℝ) * (3 / 4 * (cdf f y - cdf f x)) ≤
      n * ((cdf f y - 1 / N - m * a / 16) - (cdf f x + 1 / N + m * a / 16)) := by
    gcongr; rw [e] at hl; linarith
  rw [e]; linarith

end Rigid
