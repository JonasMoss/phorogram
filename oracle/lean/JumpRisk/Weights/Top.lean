module

public import JumpRisk.Weights.MixtureRisk

/-! # The cap from the histogram with equal bins

`top X` is the largest height of the histogram with K = ⌈n^{3/4}⌉ equal bins, and the cap is
`2 * top X`. For a bounded density with a peak it lies between the peak and four times the bound,
with a probability that is exponentially close to one (`top_bad`). -/

open MeasureTheory Set
open scoped ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.JumpRisk.Weights
open GeneralPilot

/-- The number of observations in the set A. -/
def hits {n : ℕ} (A : Set ℝ) (X : Fin n → ℝ) : ℝ := ∑ i, A.indicator (fun _ => (1:ℝ)) (X i)

/-- The number of equal bins. -/
def bins (n : ℕ) : ℕ := ⌈(n:ℝ) ^ (3/4:ℝ)⌉₊

/-- The k-th of K equal bins. -/
def bin (K k : ℕ) : Set ℝ := Ioc ((k:ℝ) / K) ((k + 1) / K)

/-- **The largest height** of the histogram with ⌈n^{3/4}⌉ equal bins. -/
def top {n : ℕ} (X : Fin n → ℝ) : ℝ := ⨆ k : Fin (bins n), bins n * hits (bin (bins n) k) X / n

variable {f : ℝ → ℝ} {θ c M m p u v : ℝ} {n : ℕ} {A : Set ℝ}

theorem hits_meas (hA : MeasurableSet A) : Measurable (hits (n := n) A) :=
  Finset.measurable_fun_sum _ fun i _ =>
    (measurable_const.indicator hA).comp (measurable_pi_apply i)

theorem hits_mem (A : Set ℝ) (X : Fin n → ℝ) : 0 ≤ hits A X ∧ hits A X ≤ n := by
  have h (x : ℝ) : 0 ≤ A.indicator (fun _ => (1:ℝ)) x ∧ A.indicator (fun _ => (1:ℝ)) x ≤ 1 := by
    by_cases hx : x ∈ A <;> simp [hx]
  refine ⟨Finset.sum_nonneg fun i _ => (h _).1, ?_⟩
  exact (Finset.sum_le_sum fun i _ => (h _).2).trans_eq (by simp)

theorem top_meas : Measurable (top (n := n)) :=
  .iSup fun _ => ((hits_meas measurableSet_Ioc).const_mul _).div_const _

theorem height_mem (n k : ℕ) (X : Fin n → ℝ) : 0 ≤ bins n * hits (bin (bins n) k) X / n ∧
    bins n * hits (bin (bins n) k) X / n ≤ bins n := by
  have h := hits_mem (bin (bins n) k) X
  have := h.1
  refine ⟨by positivity, ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [div_le_iff₀ (by exact_mod_cast hn)]
    exact mul_le_mul_of_nonneg_left h.2 (Nat.cast_nonneg _)

theorem top_mem (X : Fin n → ℝ) : 0 ≤ top X ∧ top X ≤ bins n :=
  ⟨Real.iSup_nonneg fun k => (height_mem n k X).1,
    Real.iSup_le (fun k => (height_mem n k X).2) (Nat.cast_nonneg _)⟩

theorem le_top (X : Fin n → ℝ) (k : Fin (bins n)) :
    bins n * hits (bin (bins n) k) X / n ≤ top X :=
  le_ciSup (f := fun k : Fin (bins n) => bins n * hits (bin (bins n) k) X / n)
    ⟨bins n, by rintro _ ⟨k, rfl⟩; exact (height_mem n k X).2⟩ k

/-- The exponential moment of a count. -/
theorem hits_exp {P : Measure ℝ} [IsProbabilityMeasure P] (hA : MeasurableSet A) (z : ℝ) (n : ℕ) :
    Integrable (fun X : Fin n → ℝ => Real.exp (z * hits A X)) (Measure.pi fun _ => P) ∧
    ∫ X : Fin n → ℝ, Real.exp (z * hits A X) ∂(Measure.pi fun _ => P) ≤
      Real.exp (n * (P.real A * (Real.exp z - 1))) := by
  have e1 : ∀ X : Fin n → ℝ, Real.exp (z * hits A X) =
      ∏ i, Real.exp (z * A.indicator (fun _ => (1:ℝ)) (X i)) := fun X => by
    rw [hits, Finset.mul_sum, Real.exp_sum]
  have hm : Measurable fun x => Real.exp (z * A.indicator (fun _ => (1:ℝ)) x) :=
    Real.measurable_exp.comp ((measurable_const.indicator hA).const_mul z)
  have e2 : ∀ x, Real.exp (z * A.indicator (fun _ => (1:ℝ)) x) =
      1 + A.indicator (fun _ => Real.exp z - 1) x := fun x => by
    by_cases hx : x ∈ A <;> simp [hx]
  have hi : Integrable (A.indicator fun _ => Real.exp z - 1) P := (integrable_const _).indicator hA
  have e3 : ∫ x, Real.exp (z * A.indicator (fun _ => (1:ℝ)) x) ∂P =
      1 + P.real A * (Real.exp z - 1) := by
    simp only [e2]
    rw [integral_add (integrable_const _) hi, integral_indicator hA]
    simp
  have h0 : 0 ≤ 1 + P.real A * (Real.exp z - 1) := by
    rw [← e3]; exact integral_nonneg fun _ => (Real.exp_pos _).le
  constructor
  · refine .of_bound (Real.measurable_exp.comp ((hits_meas hA).const_mul z)).aestronglyMeasurable
      (Real.exp (|z| * n)) (ae_of_all _ fun X => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    refine Real.exp_le_exp.2 ?_
    have := hits_mem A X
    exact mul_le_mul (le_abs_self z) this.2 this.1 (abs_nonneg z)
  · simp only [e1]
    have := integral_fintype_prod_eq_pow (ι := Fin n) (μ := P)
      fun x => Real.exp (z * A.indicator (fun _ => (1:ℝ)) x)
    rw [this, Fintype.card_fin, e3, Real.exp_natCast_mul]
    exact pow_le_pow_left₀ h0 (by linarith [Real.add_one_le_exp (P.real A * (Real.exp z - 1))]) n

/-- Too many observations. -/
theorem hits_up {P : Measure ℝ} [IsProbabilityMeasure P] (hA : MeasurableSet A)
    (hp : P.real A ≤ p) (n : ℕ) :
    (Measure.pi fun _ : Fin n => P).real {X | 2 * (n * p) ≤ hits A X} ≤
      Real.exp (-(n * p / 4)) := by
  obtain ⟨h1, h2⟩ := hits_exp (P := P) hA 1 n
  have h3 := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun X => (Real.exp_pos _).le) h1
    (Real.exp (2 * (n * p)))
  have e : {X : Fin n → ℝ | 2 * (n * p) ≤ hits A X} =
      {X | Real.exp (2 * (n * p)) ≤ Real.exp (1 * hits A X)} := by ext X; simp
  rw [e]
  have h4 : Real.exp (n * (P.real A * (Real.exp 1 - 1))) ≤
      Real.exp (2 * (n * p)) * Real.exp (-(n * p / 4)) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h5 := Real.exp_one_lt_d9
    have h6 : P.real A * (Real.exp 1 - 1) ≤ p * (7/4) :=
      mul_le_mul hp (by linarith) (by linarith [Real.add_one_le_exp (1:ℝ)])
        (measureReal_nonneg.trans hp)
    have := mul_le_mul_of_nonneg_left h6 (Nat.cast_nonneg (α := ℝ) n)
    linarith
  exact le_of_mul_le_mul_left (h3.trans (h2.trans h4)) (Real.exp_pos _)

/-- Too few observations. -/
theorem hits_down {P : Measure ℝ} [IsProbabilityMeasure P] (hA : MeasurableSet A) (h0 : 0 ≤ p)
    (hp : 9/10 * p ≤ P.real A) (n : ℕ) :
    (Measure.pi fun _ : Fin n => P).real {X | hits A X ≤ n * p / 2} ≤
      Real.exp (-(n * p / 20)) := by
  obtain ⟨h1, h2⟩ := hits_exp (P := P) hA (-1) n
  have h3 := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun X => (Real.exp_pos _).le) h1
    (Real.exp (-(n * p / 2)))
  have e : {X : Fin n → ℝ | hits A X ≤ n * p / 2} =
      {X | Real.exp (-(n * p / 2)) ≤ Real.exp (-1 * hits A X)} := by ext X; simp
  rw [e]
  have h4 : Real.exp (n * (P.real A * (Real.exp (-1) - 1))) ≤
      Real.exp (-(n * p / 2)) * Real.exp (-(n * p / 20)) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h5 := Real.exp_neg_one_lt_d9
    have h6 : 9/10 * p * (62/100) ≤ P.real A * (1 - Real.exp (-1)) :=
      mul_le_mul hp (by linarith) (by norm_num) measureReal_nonneg
    have h7 := mul_le_mul_of_nonneg_left h6 (Nat.cast_nonneg (α := ℝ) n)
    have h8 : 0 ≤ (n:ℝ) * p := by positivity
    linarith
  exact le_of_mul_le_mul_left (h3.trans (h2.trans h4)) (Real.exp_pos _)

theorem Setup.bin_mass (s : Setup f θ c M) {a b : ℝ} (h0 : 0 ≤ a) (hab : a ≤ b) (h1 : b ≤ 1) :
    (densLaw f).real (Ioc a b) = ∫ x in a..b, f x := by
  have hsub : Ioc a b ⊆ Ioc 0 1 := Ioc_subset_Ioc h0 h1
  have h2 : (densLaw f).real (Ioc a b) = ∫ x, (Ioc a b).indicator (fun _ => (1:ℝ)) x ∂densLaw f := by
    rw [integral_indicator measurableSet_Ioc]; simp
  rw [h2, s.law_integral, intervalIntegral.integral_of_le hab, ← integral_indicator measurableSet_Ioc,
    unitVol, ← integral_indicator measurableSet_Ioc]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  by_cases hx : x ∈ Ioc a b
  · simp only [indicator_of_mem hx, indicator_of_mem (hsub hx), mul_one]
  · simp [indicator_of_notMem hx]

/-- **The cap is wrong with small probability.** The density is at least 9m/10 on (u,v). -/
theorem top_bad (s : Setup f θ c M) (hM : 0 < M) (hm : 0 < m) (hu : 0 ≤ u) (hv : v ≤ 1)
    (hK : 2 / (bins n : ℝ) < v - u) (hn : 0 < n) (hpk : ∀ x ∈ Ioo u v, 9/10 * m ≤ f x) :
    (sampleLaw f n).real {X | ¬ (m ≤ 2 * top X ∧ 2 * top X ≤ 4 * M)} ≤
      bins n * Real.exp (-(n * (M / bins n) / 4)) + Real.exp (-(n * (m / bins n) / 20)) := by
  have := s.law_prob
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hb : 0 < bins n := Nat.ceil_pos.2 (by positivity)
  have hb' : (0:ℝ) < bins n := by exact_mod_cast hb
  set K := bins n with hKd
  have hf (a b : ℝ) : IntervalIntegrable f volume a b := by
    rw [intervalIntegrable_iff]
    exact Measure.integrableOn_of_bounded (M := M) (by simp) s.meas.aestronglyMeasurable
      (ae_of_all _ fun x => by rw [Real.norm_of_nonneg (s.nonneg x)]; exact s.le x)
  have hw (k : ℕ) : ((k:ℝ) + 1) / K - k / K = 1 / K := by ring
  -- the bin in (u,v)
  obtain ⟨k, k1, k2⟩ : ∃ k : ℕ, u ≤ (k:ℝ) / K ∧ ((k:ℝ) + 1) / K < v := by
    refine ⟨⌈u * K⌉₊, ?_, ?_⟩
    · rw [le_div_iff₀ hb']; exact Nat.le_ceil _
    · have h1 := Nat.ceil_lt_add_one (by positivity : 0 ≤ u * K)
      rw [div_lt_iff₀ hb'] at hK ⊢
      linarith
  have hkK : k < K := by
    have : ((k:ℝ) + 1) / K < 1 := k2.trans_le hv
    rw [div_lt_one hb'] at this
    have h2 : (k:ℝ) < K := by linarith
    exact_mod_cast h2
  have hk0 : (k:ℝ) / K ≤ (k + 1) / K := by gcongr; linarith
  have hlow : 9/10 * (m / K) ≤ (densLaw f).real (bin K k) := by
    rw [bin, s.bin_mass (by positivity) hk0 (k2.le.trans hv)]
    have := intervalIntegral.integral_mono_on_of_le_Ioo hk0
      (intervalIntegrable_const (c := 9/10 * m)) (hf _ _) fun x hx =>
        hpk x ⟨k1.trans_lt hx.1, hx.2.trans k2⟩
    rw [intervalIntegral.integral_const, hw, smul_eq_mul] at this
    calc _ = 1 / K * (9/10 * m) := by ring
      _ ≤ _ := this
  have hup (j : Fin K) : (densLaw f).real (bin K j) ≤ M / K := by
    have hj : ((j:ℕ):ℝ) + 1 ≤ K := by exact_mod_cast j.2
    have hj0 : ((j:ℕ):ℝ) / K ≤ ((j:ℕ) + 1) / K := by gcongr; linarith
    rw [bin, s.bin_mass (by positivity) hj0 ((div_le_one hb').2 hj)]
    have := intervalIntegral.integral_mono_on hj0 (hf _ _) (intervalIntegrable_const (c := M))
      fun x _ => s.le x
    rw [intervalIntegral.integral_const, hw, smul_eq_mul] at this
    exact this.trans_eq (by ring)
  have hsub : {X : Fin n → ℝ | ¬ (m ≤ 2 * top X ∧ 2 * top X ≤ 4 * M)} ⊆
      (⋃ j : Fin K, {X | 2 * (n * (M / K)) ≤ hits (bin K j) X}) ∪
        {X | hits (bin K k) X ≤ n * (m / K) / 2} := by
    intro X hX
    by_contra h
    simp only [mem_union, mem_iUnion, mem_ofPred_eq, not_or, not_exists, not_le] at h
    refine hX ⟨?_, ?_⟩
    · have h1 := le_top X ⟨k, hkK⟩
      have h2 : m / 2 ≤ K * hits (bin K k) X / n := by
        rw [le_div_iff₀ hn']
        have := mul_le_mul_of_nonneg_left h.2.le hb'.le
        calc m / 2 * n = K * (n * (m / K) / 2) := by field_simp
          _ ≤ _ := this
      linarith
    · have h1 : top X ≤ 2 * M := Real.iSup_le (fun j => by
        rw [div_le_iff₀ hn']
        have := mul_le_mul_of_nonneg_left (h.1 j).le hb'.le
        calc _ ≤ _ := this
          _ = _ := by field_simp) (by positivity)
      linarith
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans (add_le_add ?_ ?_))
  · refine (measureReal_iUnion_fintype_le _).trans ((Finset.sum_le_sum fun j _ =>
      hits_up measurableSet_Ioc (hup j) n).trans_eq ?_)
    simp
  · exact hits_down measurableSet_Ioc (by positivity) hlow n

end OracleCount.JumpRisk.Weights
