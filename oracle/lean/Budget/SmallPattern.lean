module

public import Budget.Defs
import Mathlib.Tactic

/-! # Patterns of the counts in the eight parts of a cell

N independent points fall into eight parts, each with probability about 1/8. The counts of the first
j parts, centred and divided by √N, are within 4 of any given numbers θ_j with θ_0 = θ_8 = 0, with a
probability that is bounded below for large N. The proof tilts the eight probabilities so that the
means are right, uses Chebyshev's inequality, and returns with the Cauchy-Schwarz inequality. -/

open MeasureTheory ProbabilityTheory Set Filter
noncomputable section
@[expose] public section
namespace OracleCount.Budget

/-! ### Finite laws -/

/-- The measure with weights q on eight points. -/
def weightLaw (q : Fin 8 → ℝ) : Measure (Fin 8) :=
  ∑ k, ENNReal.ofReal (q k) • Measure.dirac k

variable {q : Fin 8 → ℝ}

theorem weightLaw_real (h0 : ∀ k, 0 ≤ q k) (k : Fin 8) : (weightLaw q).real {k} = q k := by
  rw [weightLaw, measureReal_def, _root_.sum_apply, Finset.sum_eq_single k]
  · simp [ENNReal.toReal_ofReal (h0 k)]
  · intro j _ hj; simp [hj]
  · simp

theorem weightLaw_prob (h0 : ∀ k, 0 ≤ q k) (h1 : ∑ k, q k = 1) :
    IsProbabilityMeasure (weightLaw q) := by
  refine ⟨?_⟩
  rw [weightLaw, _root_.sum_apply]
  simp only [_root_.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun k _ => h0 k, h1, ENNReal.ofReal_one]

theorem pi_real {n : ℕ} (P : Fin n → Measure (Fin 8)) [∀ i, IsProbabilityMeasure (P i)]
    (E : Finset (Fin n → Fin 8)) :
    (Measure.pi P).real E = ∑ s ∈ E, ∏ i, (P i).real {s i} := by
  rw [← sum_measureReal_singleton]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [measureReal_def, ← univ_pi_singleton, Measure.pi_pi, ENNReal.toReal_prod]
  rfl

/-- Change of a product law, by the Cauchy-Schwarz inequality. -/
theorem change_law {n : ℕ} (P Q : Fin n → Measure (Fin 8)) [∀ i, IsProbabilityMeasure (P i)]
    [∀ i, IsProbabilityMeasure (Q i)] (hP : ∀ i k, 0 < (P i).real {k})
    (E : Finset (Fin n → Fin 8)) : (Measure.pi Q).real E ^ 2 ≤
      (Measure.pi P).real E * ∏ i, ∑ k, (Q i).real {k} ^ 2 / (P i).real {k} := by
  rw [pi_real, pi_real]
  have h1 : (∑ s ∈ E, ∏ i, (Q i).real {s i}) ^ 2 ≤ (∑ s ∈ E, ∏ i, (P i).real {s i}) *
      ∑ s ∈ E, ∏ i, (Q i).real {s i} ^ 2 / (P i).real {s i} := by
    refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul E (fun s _ => Finset.prod_nonneg fun i _ =>
      measureReal_nonneg) (fun s _ => Finset.prod_nonneg fun i _ => by positivity) fun s _ => ?_
    rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine le_of_eq ?_
    refine Finset.prod_congr rfl fun i _ => ?_
    have := (hP i (s i)).ne'
    field_simp
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ (Finset.sum_nonneg fun s _ =>
    Finset.prod_nonneg fun i _ => measureReal_nonneg))
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun s _ _ =>
    Finset.prod_nonneg fun i _ => by positivity

/-! ### Counts -/

/-- Number of points with index in S in the first j parts. -/
def partCount {n : ℕ} (S : Finset (Fin n)) (s : Fin n → Fin 8) (j : ℕ) : ℝ :=
  ∑ i, if i ∈ S ∧ (s i : ℕ) < j then 1 else 0

/-- Chebyshev's inequality for the number of points in the first j parts. -/
theorem count_cheb {n : ℕ} (S : Finset (Fin n)) (hS : 0 < S.card) (P : Fin n → Measure (Fin 8))
    [∀ i, IsProbabilityMeasure (P i)] (j : ℕ) {m : ℝ}
    (hm : ∀ i ∈ S, (P i).real {k | (k:ℕ) < j} = m) :
    (Measure.pi P).real {s | 4*√(S.card:ℝ) ≤ |partCount S s j - S.card*m|} ≤ 1/64 := by
  classical
  let φ (i : Fin n) (k : Fin 8) : ℝ := if i ∈ S ∧ (k:ℕ) < j then 1 else 0
  have hφm (i) : MemLp (φ i) 2 (P i) := by
    refine MemLp.of_bound (Measurable.of_discrete).aestronglyMeasurable 1
      (Eventually.of_forall fun k => ?_)
    simp only [φ]; split_ifs <;> simp
  have hsum : (fun s : Fin n → Fin 8 => partCount S s j) = ∑ i, fun s => φ i (s i) := by
    ext s; simp [partCount, φ, Finset.sum_apply]
  have hint (i) : ∫ s, φ i (s i) ∂Measure.pi P = if i ∈ S then m else 0 := by
    rw [integral_comp_eval (i := i) (hφm i).aestronglyMeasurable]
    by_cases hi : i ∈ S
    · have e : φ i = ({k : Fin 8 | (k:ℕ) < j}).indicator fun _ => 1 := by
        ext k; simp [φ, hi, indicator_apply]
      rw [e, integral_indicator_const _ (.of_discrete), ite_eq_left hi, smul_eq_mul, mul_one,
        hm i hi]
    · simp [φ, hi]
  have hint' (i) : Integrable (fun s : Fin n → Fin 8 => φ i (s i)) (Measure.pi P) :=
    Integrable.of_finite
  have hmean : ∫ s, partCount S s j ∂Measure.pi P = S.card*m := by
    have : (fun s : Fin n → Fin 8 => partCount S s j) = fun s => ∑ i, φ i (s i) := rfl
    rw [this, integral_finsetSum _ fun i _ => hint' i, Finset.sum_congr rfl fun i _ => hint i,
      Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  have hvar : Var[fun s => partCount S s j; Measure.pi P] ≤ S.card/4 := by
    rw [hsum, variance_sum_pi hφm]
    have h1 (i) : Var[φ i; P i] ≤ if i ∈ S then 1/4 else 0 := by
      by_cases hi : i ∈ S
      · rw [ite_eq_left hi]
        refine (variance_le_sq_of_bounded (a := 0) (b := 1) (Eventually.of_forall fun k => ?_)
          (Measurable.of_discrete).aemeasurable).trans (by norm_num)
        simp only [φ]; split_ifs <;> simp
      · have : φ i = 0 := by ext k; simp [φ, hi]
        rw [ite_eq_right hi, this, variance_zero]
    refine (Finset.sum_le_sum fun i _ => h1 i).trans (le_of_eq ?_)
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]; ring
  have hN : (0:ℝ) < S.card := by exact_mod_cast hS
  have hL : MemLp (fun s => partCount S s j) 2 (Measure.pi P) := MemLp.of_discrete
  have h2 := meas_ge_le_variance_div_sq hL (show 0 < 4*√(S.card:ℝ) by positivity)
  rw [hmean] at h2
  refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top h2).trans ?_
  rw [ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _)), mul_pow,
    Real.sq_sqrt hN.le, div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

/-- The sum of the squares of q over p, for two probability vectors on eight points. -/
theorem chi_le {p q : Fin 8 → ℝ} (hp : ∀ k, 1/16 ≤ p k) (h1 : ∑ k, p k = 1) (h2 : ∑ k, q k = 1)
    {r : ℝ} (hr : ∀ k, (q k - p k)^2 ≤ r) : ∑ k, q k^2/p k ≤ 1 + 128*r := by
  have e (k) : q k^2/p k ≤ 2*q k - p k + 16*r := by
    have hk : 0 < p k := by linarith [hp k]
    have h3 : q k^2/p k = 2*q k - p k + (q k - p k)^2/p k := by field_simp; ring
    have h4 : (q k - p k)^2/p k ≤ 16*r := by
      rw [div_le_iff₀ hk]
      nlinarith [hr k, hp k, sq_nonneg (q k - p k)]
    linarith
  refine (Finset.sum_le_sum fun k _ => e k).trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, h1, h2, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast; ring

/-- The weights that give the first j parts the mass j/8 + θ_j/R. -/
def tilt (θ : ℕ → ℝ) (R : ℝ) (k : Fin 8) : ℝ := 1/8 + (θ (k+1) - θ k)/R

theorem tilt_sum (θ : ℕ → ℝ) (R : ℝ) (h0 : θ 0 = 0) (h8 : θ 8 = 0) : ∑ k, tilt θ R k = 1 := by
  simp only [tilt, Fin.sum_univ_eight]
  simp [h0, h8]
  ring

theorem tilt_first (θ : ℕ → ℝ) (R : ℝ) (h0 : θ 0 = 0) (h8 : θ 8 = 0)
    (h : ∀ k, 0 ≤ tilt θ R k) {j : ℕ} (hj : j ≤ 8) :
    (weightLaw (tilt θ R)).real {k | (k:ℕ) < j} = j/8 + θ j/R := by
  classical
  have := weightLaw_prob h (tilt_sum θ R h0 h8)
  have e : {k : Fin 8 | (k:ℕ) < j} = ((Finset.univ.filter fun k : Fin 8 => (k:ℕ) < j) :
      Set (Fin 8)) := by ext; simp
  rw [e, ← sum_measureReal_singleton, Finset.sum_congr rfl fun k _ => weightLaw_real h k,
    Finset.sum_filter]
  simp only [tilt, Fin.sum_univ_eight]
  interval_cases j <;> simp [h0] <;> ring

/-- **The pattern.** The constant p₀ depends on the bound M for the numbers θ only. -/
theorem pattern_prob (M : ℝ) : ∃ (p₀ : ℝ) (N₀ : ℕ), 0 < p₀ ∧ 0 < N₀ ∧
    ∀ (θ : ℕ → ℝ), θ 0 = 0 → θ 8 = 0 → (∀ j, |θ j| ≤ M) →
    ∀ (n : ℕ) (ν : Measure ℝ) [IsProbabilityMeasure ν] (κ : ℝ → Fin 8), Measurable κ →
    ∀ S : Finset (Fin n), N₀ ≤ S.card → (∀ k, 1/16 ≤ ν.real (κ ⁻¹' {k}) ∧
      S.card*(ν.real (κ ⁻¹' {k}) - 1/8)^2 ≤ 1) →
    p₀ ≤ (iidLaw ν n).real {Z | ∀ j ∈ Finset.Icc 1 7,
      |partCount S (fun i => κ (Z i)) j - S.card*(j/8) - √(S.card:ℝ)*θ j| ≤ 4*√(S.card:ℝ)} := by
  classical
  refine ⟨Real.exp (-(128*(8*M^2+2)))/4, ⌈(16*M)^2⌉₊+1, by positivity, by omega, ?_⟩
  intro θ h0 h8 hθ n ν _ κ hκ S hS hν
  have hSpos : 0 < S.card := by omega
  have hN : (0:ℝ) < S.card := by exact_mod_cast hSpos
  set R := √(S.card:ℝ) with hR
  have hR0 : 0 < R := Real.sqrt_pos.mpr hN
  have hRN : R^2 = S.card := Real.sq_sqrt hN.le
  have hRM : 16*M ≤ R := by
    refine Real.le_sqrt_of_sq_le ((Nat.le_ceil _).trans ?_)
    exact_mod_cast (by omega : ⌈(16*M)^2⌉₊ ≤ S.card)
  have hdiff (k : Fin 8) : |(θ (k+1) - θ k)/R| ≤ 2*M/R := by
    rw [abs_div, abs_of_pos hR0]
    refine div_le_div_of_nonneg_right ?_ hR0.le
    linarith [abs_sub (θ (k+1)) (θ k), hθ (k+1), hθ k]
  have hsmall : 2*M/R ≤ 1/8 := by rw [div_le_iff₀ hR0]; linarith
  have hq0 (k : Fin 8) : 0 ≤ tilt θ R k := by
    have := (abs_le.mp ((hdiff k).trans hsmall)).1
    simp only [tilt]; linarith
  have hqs := tilt_sum θ R h0 h8
  -- the law of the parts
  let p (k : Fin 8) : ℝ := ν.real (κ ⁻¹' {k})
  have hκp : IsProbabilityMeasure (ν.map κ) := inferInstance
  have hpk (k) : (ν.map κ).real {k} = p k := by
    rw [map_measureReal_apply hκ (.of_discrete)]
  have hps : ∑ k, p k = 1 := by
    rw [← Finset.sum_congr rfl fun k _ => hpk k, sum_measureReal_singleton, Finset.coe_univ,
      probReal_univ]
  have hQp := weightLaw_prob hq0 hqs
  let P (_ : Fin n) : Measure (Fin 8) := ν.map κ
  let Q (i : Fin n) : Measure (Fin 8) := if i ∈ S then weightLaw (tilt θ R) else ν.map κ
  have hQi (i) : IsProbabilityMeasure (Q i) := by simp only [Q]; split_ifs <;> infer_instance
  let E : Finset (Fin n → Fin 8) := Finset.univ.filter fun s => ∀ j ∈ Finset.Icc 1 7,
    |partCount S s j - S.card*(j/8) - R*θ j| ≤ 4*R
  -- the tilted law
  have hbad (j : ℕ) (hj : j ∈ Finset.Icc 1 7) : (Measure.pi Q).real
      {s | 4*R ≤ |partCount S s j - S.card*(j/8 + θ j/R)|} ≤ 1/64 := by
    refine count_cheb S hSpos Q j fun i hi => ?_
    simp only [Q, ite_eq_left hi]
    exact tilt_first θ R h0 h8 hq0 (by have := (Finset.mem_Icc.mp hj).2; omega)
  have hQE : 1/2 ≤ (Measure.pi Q).real (E : Set (Fin n → Fin 8)) := by
    have h1 : (E : Set (Fin n → Fin 8))ᶜ ⊆ ⋃ j ∈ Finset.Icc 1 7,
        {s | 4*R ≤ |partCount S s j - S.card*(j/8 + θ j/R)|} := by
      intro s hs
      simp only [E, Finset.coe_filter, Finset.mem_univ, true_and, mem_compl_iff,
        mem_ofPred_eq, not_forall, not_le] at hs
      obtain ⟨j, hj, hs⟩ := hs
      refine mem_iUnion₂.mpr ⟨j, hj, ?_⟩
      have e : (S.card:ℝ)*(j/8 + θ j/R) = S.card*(j/8) + R*θ j := by
        rw [← hRN]; field_simp
      simp only [mem_ofPred_eq, e]
      rw [← sub_sub]; exact hs.le
    have h2 := (measureReal_mono h1 (measure_ne_top (Measure.pi Q) _)).trans
      (measureReal_biUnion_finset_le _ _)
    have h3 := h2.trans (Finset.sum_le_card_nsmul _ _ _ hbad)
    rw [Nat.card_Icc, nsmul_eq_mul] at h3
    rw [probReal_compl_eq_one_sub (.of_discrete)] at h3
    norm_num at h3 ⊢; linarith
  -- the second moment
  have hchi : ∏ i, ∑ k, (Q i).real {k}^2/(P i).real {k} ≤ Real.exp (128*(8*M^2+2)) := by
    have h1 (i) : ∑ k, (Q i).real {k}^2/(P i).real {k} ≤
        if i ∈ S then 1 + 128*((8*M^2+2)/S.card) else 1 := by
      by_cases hi : i ∈ S
      · simp only [Q, P, ite_eq_left hi, weightLaw_real hq0, hpk]
        refine chi_le (fun k => (hν k).1) hps hqs fun k => ?_
        rw [le_div_iff₀ hN]
        have h2 : (tilt θ R k - 1/8)^2 ≤ (2*M/R)^2 := by
          rw [tilt, add_sub_cancel_left]; exact sq_le_sq' (abs_le.mp (hdiff k)).1
            (abs_le.mp (hdiff k)).2
        have h3 : (2*M/R)^2*S.card = 4*M^2 := by rw [← hRN]; field_simp; ring
        have h4 := mul_le_mul_of_nonneg_right h2 hN.le
        have h5 : (p k - 1/8)^2*S.card ≤ 1 := by rw [mul_comm]; exact (hν k).2
        have h6 : (tilt θ R k - p k)^2 ≤ 2*(tilt θ R k - 1/8)^2 + 2*(p k - 1/8)^2 := by
          nlinarith [sq_nonneg (tilt θ R k - 1/8 + (p k - 1/8))]
        nlinarith [mul_le_mul_of_nonneg_right h6 hN.le]
      · simp only [Q, P, ite_eq_right hi, hpk]
        refine le_of_eq ((Finset.sum_congr rfl fun k _ => ?_).trans hps)
        have : p k ≠ 0 := by have := (hν k).1; simp only [p]; linarith
        field_simp
    refine (Finset.prod_le_prod₀ (fun i _ => Finset.sum_nonneg fun k _ => by positivity)
      fun i _ => h1 i).trans ?_
    rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]
    have h2 : 1 + 128*((8*M^2+2)/S.card) ≤ Real.exp (128*((8*M^2+2)/S.card)) := by
      linarith [Real.add_one_le_exp (128*((8*M^2+2)/S.card))]
    refine (pow_le_pow_left₀ (by positivity) h2 _).trans (le_of_eq ?_)
    rw [← Real.exp_natCast_mul]; congr 1; field_simp
  have hmain := change_law P Q (fun i k => by
    simp only [P, hpk]; have := (hν k).1; simp only [p]; linarith) E
  have hPE : (Measure.pi P).real (E : Set (Fin n → Fin 8)) = (iidLaw ν n).real
      {Z | ∀ j ∈ Finset.Icc 1 7, |partCount S (fun i => κ (Z i)) j - S.card*(j/8) - R*θ j| ≤
        4*R} := by
    have h1 := measurePreserving_pi (fun _ : Fin n => ν) P fun _ => ⟨hκ, rfl⟩
    rw [← h1.measureReal_preimage (MeasurableSet.of_discrete).nullMeasurableSet]
    congr 1
    ext Z; simp [E]
  rw [← hPE]
  have h9 : (0:ℝ) ≤ (Measure.pi P).real E := measureReal_nonneg
  have h10 : (1/2:ℝ)^2 ≤ (Measure.pi P).real E * Real.exp (128*(8*M^2+2)) :=
    ((pow_le_pow_left₀ (by norm_num) hQE 2).trans hmain).trans (mul_le_mul_of_nonneg_left hchi h9)
  rw [Real.exp_neg, div_le_iff₀ (by norm_num), inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  linarith

end OracleCount.Budget
