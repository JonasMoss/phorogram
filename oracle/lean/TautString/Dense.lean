module

public import TautString.WindowMoment

/-! # Windows shorter than 1/n

Remark (S) of the note. A short window has a large error only if it has many observations.

* `lintegral_choose`: the expected number of m-tuples of observations in a set of probability P is
  binom(n, m) P^m.
* `gapErr_le_count`: the error in a window is at most its share of observations plus its probability.
* `dev_short_moment`: E D_l^k 1{D_l ≥ ε/2} ≤ C (nε)^{-k} n^{-k} (nl)^{2k+2} for windows with nl ≤ 2.
  This suffices for the weights l^{-k} of the note. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
noncomputable section
@[expose] public section
namespace OracleCount.TautString
open GeneralPilot SharpRisk

variable {f : ℝ → ℝ} {n : ℕ} {X : Fin n → ℝ} {x y z p q l w c ε : ℝ}

/-- The number of observations in a set. -/
def cnt (X : Fin n → ℝ) (A : Set ℝ) : ℕ := by
  classical exact (Finset.univ.filter fun i => X i ∈ A).card

/-- The mean number of m-tuples of observations in A. -/
theorem lintegral_choose (μ : Measure ℝ) [IsProbabilityMeasure μ] {A : Set ℝ}
    (hA : MeasurableSet A) (n m : ℕ) :
    ∫⁻ X : Fin n → ℝ, ((cnt X A).choose m : ℝ≥0∞) ∂iidLaw μ n = n.choose m * μ A ^ m := by
  classical
  have h1 (X : Fin n → ℝ) : ((cnt X A).choose m : ℝ≥0∞) =
      ∑ s ∈ Finset.powersetCard m (Finset.univ : Finset (Fin n)),
        (Set.univ.pi fun i => if i ∈ s then A else univ).indicator 1 X := by
    have h2 : Finset.powersetCard m (Finset.univ.filter fun i => X i ∈ A) =
        (Finset.powersetCard m (Finset.univ : Finset (Fin n))).filter fun s => ∀ i ∈ s, X i ∈ A := by
      ext s
      simp only [Finset.mem_powersetCard, Finset.mem_filter, Finset.subset_iff, Finset.mem_univ,
        true_and, implies_true]
      exact and_comm
    have h3 (s : Finset (Fin n)) : (Set.univ.pi fun i => if i ∈ s then A else univ).indicator
        (1 : (Fin n → ℝ) → ℝ≥0∞) X = if ∀ i ∈ s, X i ∈ A then 1 else 0 := by
      rw [indicator_apply]
      refine if_congr ?_ rfl rfl
      simp only [Set.mem_univ_pi]
      refine forall_congr' fun i => ?_
      by_cases h : i ∈ s <;> simp [h]
    simp only [h3]
    rw [Finset.sum_boole, ← h2, Finset.card_powersetCard]
    simp only [cnt]
  have hm (s : Finset (Fin n)) :
      MeasurableSet (Set.univ.pi fun i => if i ∈ s then A else (univ : Set ℝ)) :=
    MeasurableSet.univ_pi fun i => by split_ifs; exacts [hA, MeasurableSet.univ]
  simp only [h1]
  rw [lintegral_finsetSum _ fun s _ => measurable_one.indicator (hm s)]
  have h4 : ∀ s ∈ Finset.powersetCard m (Finset.univ : Finset (Fin n)),
      ∫⁻ X, (Set.univ.pi fun i => if i ∈ s then A else univ).indicator 1 X ∂iidLaw μ n =
        μ A ^ m := fun s hs => by
    rw [lintegral_indicator_one (hm s), iidLaw, Measure.pi_pi]
    have h5 (i : Fin n) : μ (if i ∈ s then A else univ) = if i ∈ s then μ A else 1 := by
      split_ifs <;> simp
    simp only [h5, Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const,
      (Finset.mem_powersetCard.1 hs).2]
  rw [Finset.sum_congr rfl h4, Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul,
    Finset.card_fin]

theorem cnt_measurable {A : Set ℝ} (hA : MeasurableSet A) :
    Measurable fun X : Fin n → ℝ => cnt X A := by
  classical
  simp only [cnt, Finset.card_filter]
  exact Finset.measurable_fun_sum _ fun i _ =>
    Measurable.ite (measurable_pi_apply i hA) measurable_const measurable_const

/-- Large powers of a count are bounded by the number of tuples. -/
theorem pow_le_choose {N m : ℕ} (h : m ≤ N) :
    (N:ℝ)^m ≤ (m^m * m.factorial : ℕ) * (N.choose m : ℝ) := by
  have h1 := Nat.pow_sub_le_descFactorial N m
  rw [Nat.descFactorial_eq_factorial_mul_choose] at h1
  have h2 : N ≤ m * (N+1-m) ∨ m = 0 := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · exact .inr h0
    · left
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
      rw [show m + d + 1 - m = d + 1 by omega]; nlinarith
  rcases h2 with h2 | rfl
  · have : N^m ≤ m^m * m.factorial * N.choose m :=
      calc N^m ≤ (m*(N+1-m))^m := Nat.pow_le_pow_left h2 m
        _ = m^m * (N+1-m)^m := mul_pow _ _ _
        _ ≤ m^m * (m.factorial * N.choose m) := Nat.mul_le_mul_left _ h1
        _ = _ := (mul_assoc _ _ _).symm
    exact_mod_cast this
  · simp

/-- The m-th moment of a count, on the event that it is at least m. -/
theorem count_moment (μ : Measure ℝ) [IsProbabilityMeasure μ] {A : Set ℝ}
    (hA : MeasurableSet A) (n m : ℕ) :
    ∫⁻ X : Fin n → ℝ, ENNReal.ofReal (if m ≤ cnt X A then (cnt X A : ℝ)^m else 0) ∂iidLaw μ n ≤
      ENNReal.ofReal ((m^m * m.factorial : ℕ) * (n * μ.real A)^m) := by
  have h1 : ∀ X : Fin n → ℝ, ENNReal.ofReal (if m ≤ cnt X A then (cnt X A : ℝ)^m else 0) ≤
      (m^m * m.factorial : ℕ) * ((cnt X A).choose m : ℝ≥0∞) := fun X => by
    split_ifs with h
    · refine (ENNReal.ofReal_le_ofReal (pow_le_choose h)).trans_eq ?_
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
    · simp
  refine (lintegral_mono h1).trans ?_
  rw [lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _), lintegral_choose μ hA,
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, mul_pow,
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow measureReal_nonneg, ofReal_measureReal]
  gcongr
  rw [← Nat.cast_pow, ENNReal.ofReal_natCast]
  exact_mod_cast Nat.choose_le_pow n m

theorem densLaw_Icc_le (hf : H1Density f) (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ 1) :
    (densLaw f).real (Icc p q) ≤ prim f q - prim f p := by
  have hac : densLaw f ≪ volume :=
    (withDensity_absolutelyContinuous _ _).trans Measure.restrict_le_self.absolutelyContinuous
  have := hf.prob
  rw [← measureReal_congr (hac.ae_le Ico_ae_eq_Icc), ← hf.law_ext,
    densLaw_Ico hf.dens hp hpq hq, prim_clip ⟨hp, hpq.trans hq⟩, prim_clip ⟨hp.trans hpq, hq⟩]

/-- Two events that agree outside A have shares that differ by at most the share of A. -/
theorem share_diff (X : Fin n → ℝ) (A : Set ℝ) (φ ψ : ℝ → Prop) [DecidablePred φ] [DecidablePred ψ]
    (h : ∀ t ∉ A, (φ t ↔ ψ t)) :
    |(∑ i, if φ (X i) then (1:ℝ) else 0)/n - (∑ i, if ψ (X i) then (1:ℝ) else 0)/n| ≤
      cnt X A / n := by
  classical
  have hc : (cnt X A : ℝ) = ∑ i, if X i ∈ A then (1:ℝ) else 0 := by
    rw [cnt, Finset.sum_boole]
  rw [← sub_div, abs_div, Nat.abs_cast, ← Finset.sum_sub_distrib, hc]
  refine div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun i _ => ?_)) n.cast_nonneg
  by_cases ht : X i ∈ A
  · rw [ite_eq_left ht]; split_ifs <;> norm_num
  · simp [ht, h _ ht]

/-- The error in a window is at most its share of observations plus its probability. -/
theorem gapErr_le_count (hf : H1Density f) (hp : 0 ≤ p) (hq : q ≤ 1)
    (hy : y ∈ Icc p q) (hz : z ∈ Icc p q) :
    gapErr f X y z ≤ cnt X (Icc p q) / n + (prim f q - prim f p) := by
  have hm {s t : ℝ} (hs : p ≤ s) (hst : s ≤ t) (ht : t ≤ q) : prim f s ≤ prim f t := by
    rw [← prim_clip ⟨hp.trans hs, (hst.trans ht).trans hq⟩,
      ← prim_clip ⟨(hp.trans hs).trans hst, ht.trans hq⟩]
    exact hf.dens.mono hst
  have h1 := hm le_rfl hy.1 hy.2
  have h2 := hm hy.1 hy.2 le_rfl
  have h3 := hm le_rfl hz.1 hz.2
  have h4 := hm hz.1 hz.2 le_rfl
  have fin {A B : ℝ} (hA : |A - B| ≤ cnt X (Icc p q) / n) :
      |(A - prim f z) - (B - prim f y)| ≤ cnt X (Icc p q) / n + (prim f q - prim f p) := by
    rw [abs_le] at hA ⊢; constructor <;> linarith [hA.1, hA.2]
  have side (t : ℝ) (ht : t ∉ Icc p q) : (t < y ∧ t < z) ∨ (y < t ∧ z < t) := by
    rcases lt_or_ge t p with h | h
    · exact .inl ⟨h.trans_le hy.1, h.trans_le hz.1⟩
    · have : q < t := not_le.1 fun h' => ht ⟨h, h'⟩
      exact .inr ⟨hy.2.trans_lt this, hz.2.trans_lt this⟩
  refine gapErr_le fun b c => ?_
  cases b <;> cases c
  · exact fin (share_diff X _ (· < z) (· < y) fun t ht => (side t ht).elim
      (fun h => iff_of_true h.2 h.1) fun h => iff_of_false h.2.not_gt h.1.not_gt)
  · exact fin (share_diff X _ (· < z) (· ≤ y) fun t ht => (side t ht).elim
      (fun h => iff_of_true h.2 h.1.le) fun h => iff_of_false h.2.not_gt h.1.not_ge)
  · exact fin (share_diff X _ (· ≤ z) (· < y) fun t ht => (side t ht).elim
      (fun h => iff_of_true h.2.le h.1) fun h => iff_of_false h.2.not_ge h.1.not_gt)
  · exact fin (share_diff X _ (· ≤ z) (· ≤ y) fun t ht => (side t ht).elim
      (fun h => iff_of_true h.2.le h.1.le) fun h => iff_of_false h.2.not_ge h.1.not_ge)

/-- The probability of an interval is at most a constant times its length. -/
theorem exists_mass_le (hf : H1Density f) : ∃ B : ℝ, 1 ≤ B ∧ ∀ l r, 0 ≤ l → l ≤ r → r ≤ 1 →
    prim f r - prim f l ≤ B * (r - l) := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0:ℝ) 1)
    hf.dens.cont.continuousOn
  refine ⟨max 1 B, le_max_left _ _, fun l r hl hlr hr => ?_⟩
  rw [← prim_clip ⟨hl.trans hlr, hr⟩, ← prim_clip ⟨hl, hlr.trans hr⟩, prim_sub hf.dens.cont]
  have := intervalIntegral.integral_mono_on (μ := volume) hlr
    (hf.dens.cont.intervalIntegrable _ _) (intervalIntegrable_const (c := max 1 B)) fun x hx =>
      ((le_abs_self _).trans (hB x ⟨hl.trans hx.1, hx.2.trans hr⟩)).trans (le_max_right _ _)
  rw [intervalIntegral.integral_const, smul_eq_mul] at this
  linarith

/-- The part of a window in [0,1] is an interval, and its probability is at most B times the
length. -/
theorem exists_window (hf : H1Density f) : ∃ B : ℝ, 1 ≤ B ∧ ∀ c ∈ Icc (0:ℝ) 1, ∀ w : ℝ, 0 < w →
    ∃ p q : ℝ, 0 ≤ p ∧ p ≤ q ∧ q ≤ 1 ∧ prim f q - prim f p ≤ B * w ∧
      ∀ y ∈ Icc (c-w) (c+w) ∩ Icc 0 1, y ∈ Icc p q := by
  obtain ⟨B, hB, hP⟩ := exists_mass_le hf
  refine ⟨2*B, by linarith, fun c hc w hw => ⟨max 0 (c-w), min 1 (c+w), le_max_left _ _, ?_,
    min_le_left _ _, ?_, fun y hy => ⟨max_le hy.2.1 hy.1.1, le_min hy.2.2 hy.1.2⟩⟩⟩
  · exact (max_le hc.1 (by linarith) : max 0 (c-w) ≤ c).trans (le_min hc.2 (by linarith))
  · have h0 : max 0 (c-w) ≤ min 1 (c+w) :=
      (max_le hc.1 (by linarith) : max 0 (c-w) ≤ c).trans (le_min hc.2 (by linarith))
    refine (hP _ _ (le_max_left _ _) h0 (min_le_left _ _)).trans ?_
    have h2 : min 1 (c+w) - max 0 (c-w) ≤ 2*w := by
      linarith [min_le_right 1 (c+w), le_max_right 0 (c-w)]
    calc _ ≤ B*(2*w) := mul_le_mul_of_nonneg_left h2 (by linarith)
      _ = _ := by ring

/-- **Short windows.** The k-th moment of D_w on the event D_w ≥ ε/2, for n w ≤ 2. -/
theorem dev_short_moment (hf : H1Density f) (k : ℕ) : ∃ C N₀ : ℝ, 0 ≤ C ∧ 1 ≤ N₀ ∧ ∀ n : ℕ, 0 < n →
    ∀ ε, N₀ ≤ n*ε → ∀ w : ℝ, 0 < w → n*w ≤ 2 → ∀ c ∈ Icc (0:ℝ) 1,
    ∫⁻ X, ENNReal.ofReal (if ε/2 ≤ dev f X w c then dev f X w c ^ k else 0) ∂sampleLaw f n ≤
      ENNReal.ofReal (C * ((1/n)^k * (1/(n*ε))^k * (n*w)^(2*k+2))) := by
  obtain ⟨B, hB, hwin⟩ := exists_window hf
  have := hf.prob
  let m := 2*k+2
  refine ⟨8^k * ((m^m * m.factorial : ℕ) * B^m), max (8*B) (4*m), by positivity,
    le_max_of_le_left (by linarith), fun n hn ε hε w hw hnw c hc => ?_⟩
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  obtain ⟨hε1, hε2⟩ := max_le_iff.1 hε
  have hnε : 0 < n*ε := by linarith
  have hε0 : 0 < ε := pos_of_mul_pos_right hnε hn0.le
  obtain ⟨p, q, hp, hpq, hq, hP, hmem⟩ := hwin c hc w hw
  have hP' : prim f q - prim f p ≤ ε/4 := by
    refine hP.trans ?_
    have : B*(n*w) ≤ B*2 := mul_le_mul_of_nonneg_left hnw (by linarith)
    refine le_of_mul_le_mul_left ?_ hn0
    linarith
  have hA : MeasurableSet (Icc p q) := measurableSet_Icc
  let a := 8^k * ((1/(n:ℝ))^k * (1/(n*ε))^k)
  have ha : 0 ≤ a := by positivity
  have key (X : Fin n → ℝ) : ENNReal.ofReal (if ε/2 ≤ dev f X w c then dev f X w c ^ k else 0) ≤
      ENNReal.ofReal a * ENNReal.ofReal (if m ≤ cnt X (Icc p q) then
        (cnt X (Icc p q) : ℝ)^m else 0) := by
    split_ifs with h1 h2 h2
    · rw [← ENNReal.ofReal_mul ha]
      refine ENNReal.ofReal_le_ofReal ?_
      let N : ℝ := cnt X (Icc p q)
      have hd : dev f X w c ≤ N/n + (prim f q - prim f p) := dev_le hc hw.le fun y hy z hz =>
        gapErr_le_count hf hp hq (hmem y hy) (hmem z hz)
      have h3 : ε/4 ≤ N/n := by linarith
      have h4 : dev f X w c ≤ 2*N/n := by rw [mul_div_assoc]; linarith
      have h5 : 1 ≤ 4*N*(1/(n*ε)) := by
        rw [mul_one_div, one_le_div hnε]
        have := (le_div_iff₀ hn0).1 h3
        linarith
      have hN1 : 1 ≤ N := by
        have : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
        exact this.trans (Nat.cast_le.2 h2)
      calc dev f X w c ^ k ≤ (2*N/n)^k * (4*N*(1/(n*ε)))^k :=
            (pow_le_pow_left₀ dev_nonneg h4 k).trans
              (le_mul_of_one_le_right (by positivity) (one_le_pow₀ h5))
        _ = a * N^(2*k) := by
            simp only [a]
            rw [show (8:ℝ)^k = 2^k*4^k by rw [← mul_pow]; norm_num, two_mul k, pow_add, ← mul_pow,
              ← mul_pow, ← mul_pow, ← mul_pow, ← mul_pow, ← mul_pow]
            congr 1; ring
        _ ≤ a * N^m := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hN1 (by omega)) ha
    · exfalso
      have hd : dev f X w c ≤ cnt X (Icc p q)/n + (prim f q - prim f p) :=
        dev_le hc hw.le fun y hy z hz => gapErr_le_count hf hp hq (hmem y hy) (hmem z hz)
      have h3 : ε/4 ≤ cnt X (Icc p q)/n := by linarith
      have h4 := (le_div_iff₀ hn0).1 h3
      have h5 : (cnt X (Icc p q) : ℝ) < m := by exact_mod_cast not_le.1 h2
      linarith
    · simp
    · simp
  refine (lintegral_mono key).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul_right (count_moment (densLaw f) hA n m) _).trans ?_
  rw [← ENNReal.ofReal_mul ha]
  refine ENNReal.ofReal_le_ofReal ?_
  have h6 : (n * (densLaw f).real (Icc p q))^m ≤ B^m * (n*w)^m := by
    rw [← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ m
    calc _ ≤ n*(B*w) := mul_le_mul_of_nonneg_left ((densLaw_Icc_le hf hp hpq hq).trans hP) hn0.le
      _ = _ := by ring
  calc _ ≤ a * ((m^m * m.factorial : ℕ) * (B^m * (n*w)^m)) := by gcongr
    _ = _ := by simp only [a, m]; ring

end OracleCount.TautString
