module

public import FreeCuts.Interface

/-!
# The empirical law is close to the uniform law

Chebyshev's inequality on a grid. The probability of a deviation of more than `δ` is `O(1/n)`.
-/

open MeasureTheory Set ProbabilityTheory
open scoped Classical
noncomputable section
@[expose] public section
namespace FreeCuts

variable {n : ℕ}

instance unitProb : IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) :=
  ⟨by simp⟩

instance unifProb (n : ℕ) : IsProbabilityMeasure (unif n) := by unfold unif; infer_instance

theorem cnt_eq_sum (U : Fin n → ℝ) (a b : ℝ) :
    (cnt U a b : ℝ) = ∑ i, (Icc a b).indicator 1 (U i) := by
  simp [cnt, indicator_apply]

theorem measurable_cnt (a b : ℝ) : Measurable fun U : Fin n → ℝ => (cnt U a b : ℝ) := by
  simp only [cnt_eq_sum]
  exact Finset.measurable_fun_sum _ fun i _ =>
    (measurable_one.indicator measurableSet_Icc).comp (measurable_pi_apply i)

theorem cnt_mono (U : Fin n → ℝ) {a b a' b' : ℝ} (h : a' ≤ a) (h' : b ≤ b') :
    cnt U a b ≤ cnt U a' b' :=
  Finset.card_le_card fun _ => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_Icc]
    exact fun hi => ⟨h.trans hi.1, hi.2.trans h'⟩

/-- Chebyshev's inequality for the number of observations in one interval. -/
theorem cnt_chebyshev {s t ε : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) (hε : 0 < ε)
    (hn : 0 < n) :
    unif n {U | ε * n ≤ |cnt U s t - n * (t - s)|} ≤ ENNReal.ofReal (1 / ε ^ 2 / n) := by
  let g : ℝ → ℝ := (Icc s t).indicator 1
  have hg : Measurable g := measurable_one.indicator measurableSet_Icc
  have hg1 (x) : g x ∈ Icc (0 : ℝ) 1 := by
    by_cases h : x ∈ Icc s t <;> simp [g, h]
  have hL : MemLp g 2 (volume.restrict (Icc (0 : ℝ) 1)) :=
    .of_bound hg.aestronglyMeasurable 1 (.of_forall fun x => by
      rw [Real.norm_of_nonneg (hg1 x).1]; exact (hg1 x).2)
  have he (i : Fin n) := measurePreserving_eval (fun _ : Fin n => volume.restrict (Icc (0 : ℝ) 1)) i
  have hLi (i : Fin n) : MemLp (fun U : Fin n → ℝ => g (U i)) 2 (unif n) :=
    hL.comp_measurePreserving (he i)
  have hX : (fun U : Fin n → ℝ => (cnt U s t : ℝ)) = ∑ i, fun U : Fin n → ℝ => g (U i) := by
    funext U; rw [cnt_eq_sum]; simp [g]
  have hXL : MemLp (fun U : Fin n → ℝ => (cnt U s t : ℝ)) 2 (unif n) := by
    rw [hX]; exact memLp_finsetSum' _ fun i _ => hLi i
  have hmean : ∫ x, g x ∂volume.restrict (Icc (0 : ℝ) 1) = t - s := by
    rw [integral_indicator_one measurableSet_Icc, measureReal_restrict_apply measurableSet_Icc,
      inter_eq_left.mpr (Icc_subset_Icc hs ht)]
    simp [hst]
  have hE : ∫ U, (cnt U s t : ℝ) ∂unif n = n * (t - s) := by
    simp only [cnt_eq_sum]
    rw [integral_finsetSum _ fun i _ => (hLi i).integrable (by norm_num)]
    have (i : Fin n) : ∫ U, (Icc s t).indicator 1 (U i) ∂unif n = t - s := by
      rw [← hmean, ← (he i).map_eq, integral_map (he i).aemeasurable hg.aestronglyMeasurable]
      rfl
    rw [Finset.sum_congr rfl fun i _ => this i]; simp; ring
  have hV : Var[fun U : Fin n → ℝ => (cnt U s t : ℝ); unif n] ≤ n := by
    rw [hX, unif, variance_sum_pi fun _ => hL]
    calc _ ≤ ∑ i : Fin n, ((1 - 0 : ℝ) / 2) ^ 2 := Finset.sum_le_sum fun i _ =>
          variance_le_sq_of_bounded (.of_forall hg1) hg.aemeasurable
      _ ≤ n := by simp; norm_num; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h := meas_ge_le_variance_div_sq hXL (c := ε * n) (by positivity)
  rw [hE] at h
  refine h.trans (ENNReal.ofReal_le_ofReal ?_)
  calc _ ≤ n / (ε * n) ^ 2 := by gcongr
    _ = _ := by field_simp

/-- **Closeness.** Outside an event of probability `O(1/n)` the number of observations in every
interval `[s,t]` differs from `n (t-s)` by at most `δ n`. -/
theorem cnt_close {δ : ℝ} (hδ : 0 < δ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 0 < n → ∃ B : Set (Fin n → ℝ),
    MeasurableSet B ∧ unif n B ≤ ENNReal.ofReal (C / n) ∧
      ∀ U ∉ B, ∀ s t, 0 ≤ s → s ≤ t → t ≤ 1 → |cnt U s t - n * (t - s)| ≤ δ * n := by
  obtain ⟨K, hK⟩ := exists_nat_gt (4 / δ)
  have hK0 : (0 : ℝ) < K := (by positivity : 0 < 4 / δ).trans hK
  have hKδ : 2 / K ≤ δ / 2 := by
    rw [div_lt_iff₀ hδ] at hK; rw [div_le_iff₀ hK0]; linarith
  let I : Finset (ℕ × ℕ) := (Finset.range (K + 1) ×ˢ Finset.range (K + 1)).filter
    fun p => p.1 ≤ p.2
  let A (n : ℕ) (p : ℕ × ℕ) : Set (Fin n → ℝ) :=
    {U | δ / 2 * n ≤ |(cnt U (p.1 / K) (p.2 / K) : ℝ) - n * ((p.2 : ℝ) / K - p.1 / K)|}
  refine ⟨I.card * (1 / (δ / 2) ^ 2), by positivity, fun n hn => ⟨⋃ p ∈ I, A n p, ?_, ?_, ?_⟩⟩
  · exact Finset.measurableSet_biUnion _ fun p _ =>
      measurableSet_le measurable_const ((measurable_cnt _ _).sub_const _).abs
  · refine (measure_biUnion_finset_le _ _).trans ?_
    rw [mul_div_assoc, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, ← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun p hp => ?_
    simp only [I, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
    have h1 : (p.1 : ℝ) ≤ p.2 := by exact_mod_cast hp.2
    have h2 : (p.2 : ℝ) ≤ K := by exact_mod_cast Nat.lt_succ_iff.mp hp.1.2
    exact cnt_chebyshev (by positivity) (by gcongr) ((div_le_one hK0).mpr h2) (by positivity) hn
  · intro U hU s t hs hst ht
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have key (k l : ℕ) (hkl : k ≤ l) (hl : l ≤ K) :
        |(cnt U (k / K) (l / K) : ℝ) - n * ((l : ℝ) / K - k / K)| < δ / 2 * n := by
      by_contra h
      refine hU (mem_iUnion₂.mpr ⟨(k, l), ?_, not_lt.mp h⟩)
      simp only [I, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      omega
    have hd : 2 / K * n ≤ δ / 2 * n := by gcongr
    have hsK : 0 ≤ s * K := by positivity
    have htK : 0 ≤ t * K := by have := hs.trans hst; positivity
    have a1 := Nat.floor_le hsK
    have a2 := Nat.lt_floor_add_one (s * K)
    have a3 := Nat.le_ceil (t * K)
    have a4 := Nat.ceil_lt_add_one htK
    have hm : s * K ≤ t * K := by gcongr
    have c1 : ⌈t * K⌉₊ ≤ K := Nat.ceil_le.mpr (by nlinarith)
    have b1 : (⌊s * K⌋₊ : ℝ) / K ≤ s := (div_le_iff₀ hK0).mpr a1
    have b2 : s ≤ ((⌊s * K⌋₊ + 1 : ℕ) : ℝ) / K := by
      rw [le_div_iff₀ hK0]; push_cast; exact a2.le
    have b3 : t ≤ (⌈t * K⌉₊ : ℝ) / K := (le_div_iff₀ hK0).mpr a3
    have b1' : s - 1 / K ≤ (⌊s * K⌋₊ : ℝ) / K := by
      rw [le_div_iff₀ hK0, sub_mul, one_div_mul_cancel hK0.ne']; linarith
    have b3' : (⌈t * K⌉₊ : ℝ) / K ≤ t + 1 / K := by
      rw [div_le_iff₀ hK0, add_mul, one_div_mul_cancel hK0.ne']; exact a4.le
    have e2 : (2 : ℝ) / K = 1 / K + 1 / K := by ring
    rw [abs_le]
    constructor
    · rcases lt_or_ge ⌈t * K⌉₊ (⌊s * K⌋₊ + 1 + 1) with h | h
      · have h1 : (⌈t * K⌉₊ : ℝ) ≤ ⌊s * K⌋₊ + 1 := by exact_mod_cast Nat.lt_succ_iff.mp h
        have h2 : t - s ≤ 2 / K := by
          rw [le_div_iff₀ hK0]; nlinarith
        have h3 : n * (t - s) ≤ n * (2 / K) := by gcongr
        have h4 : (0 : ℝ) ≤ cnt U s t := by positivity
        nlinarith
      · obtain ⟨l, hl⟩ : ∃ l, ⌈t * K⌉₊ = l + 1 := ⟨⌈t * K⌉₊ - 1, by omega⟩
        have h1 := (abs_lt.mp (key (⌊s * K⌋₊ + 1) l (by omega) (by omega))).1
        have b4 : (l : ℝ) / K ≤ t := by
          rw [div_le_iff₀ hK0]; rw [hl] at a4; push_cast at a4; linarith
        have b4' : t - 1 / K ≤ (l : ℝ) / K := by
          rw [hl] at b3; push_cast at b3; rw [add_div] at b3; linarith
        have b2' : ((⌊s * K⌋₊ + 1 : ℕ) : ℝ) / K ≤ s + 1 / K := by
          push_cast; rw [add_div]; linarith
        have h2 : (cnt U ((⌊s * K⌋₊ + 1 : ℕ) / K) (l / K) : ℝ) ≤ cnt U s t := by
          exact_mod_cast cnt_mono U b2 b4
        have h3 : n * (t - s - 2 / K) ≤ n * ((l : ℝ) / K - (⌊s * K⌋₊ + 1 : ℕ) / K) :=
          mul_le_mul_of_nonneg_left (by linarith) hn'.le
        nlinarith
    · have h1 := (abs_lt.mp (key ⌊s * K⌋₊ ⌈t * K⌉₊
        (by exact_mod_cast (Nat.floor_le_ceil _).trans (Nat.ceil_mono hm)) c1)).2
      have h2 : (cnt U s t : ℝ) ≤ cnt U (⌊s * K⌋₊ / K) (⌈t * K⌉₊ / K) := by
        exact_mod_cast cnt_mono U b1 b3
      have h3 : n * ((⌈t * K⌉₊ : ℝ) / K - ⌊s * K⌋₊ / K) ≤ n * (t - s + 2 / K) :=
        mul_le_mul_of_nonneg_left (by linarith) hn'.le
      nlinarith

end FreeCuts
