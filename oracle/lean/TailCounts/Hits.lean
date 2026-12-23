module

public import TailCounts.Variance

/-! Numbers of iid observations in fixed sets: mean, deviation, and counts of local events. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section
@[expose] public section
namespace OracleCount

variable {α : Type*} {n : ℕ}

/-- Number of observations in A. -/
def TailCounts.hits (X : Fin n → α) (A : Set α) : ℝ := ∑ k, A.indicator (fun _ => (1 : ℝ)) (X k)

open TailCounts (hits)

theorem indicator_one_nonneg (A : Set α) (x : α) : 0 ≤ A.indicator (fun _ => (1 : ℝ)) x :=
  indicator_nonneg (fun _ _ => zero_le_one) x

theorem indicator_one_le (A : Set α) (x : α) : A.indicator (fun _ => (1 : ℝ)) x ≤ 1 :=
  indicator_le_self' (f := fun _ => (1 : ℝ)) (fun _ _ => zero_le_one) x

theorem hits_mono (X : Fin n → α) {A B : Set α} (h : A ⊆ B) : hits X A ≤ hits X B :=
  Finset.sum_le_sum fun _ _ => indicator_le_indicator_of_subset h (fun _ => zero_le_one) _

theorem hits_nonneg (X : Fin n → α) (A : Set α) : 0 ≤ hits X A :=
  Finset.sum_nonneg fun _ _ => indicator_one_nonneg A _

theorem hits_le (X : Fin n → α) (A : Set α) : hits X A ≤ n := by
  refine (Finset.sum_le_sum fun k _ => indicator_one_le A (X k)).trans ?_
  simp

theorem exists_mem_of_hits_pos {X : Fin n → α} {A : Set α} (h : 0 < hits X A) : ∃ k, X k ∈ A := by
  by_contra! hn
  simp [hits, hn] at h

theorem exists_mem_diff {X : Fin n → α} {A B : Set α} (h : hits X A < hits X B) :
    ∃ k, X k ∈ B ∧ X k ∉ A := by
  by_contra! hn
  refine h.not_ge (Finset.sum_le_sum fun k _ => ?_)
  by_cases hk : X k ∈ B
  · simp [hk, hn k hk]
  · simp [hk, indicator_one_nonneg]

theorem hits_update (X : Fin n → α) (A : Set α) (k : Fin n) (y : α) :
    hits X A - hits (Function.update X k y) A =
      A.indicator (fun _ => (1 : ℝ)) (X k) - A.indicator (fun _ => (1 : ℝ)) y := by
  classical
  unfold hits
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single k]
  · simp
  · intro i _ hi; simp [hi]
  · simp

variable [MeasurableSpace α]

/-- Law of n iid observations from ν. -/
abbrev sampleLaw (n : ℕ) (ν : Measure α) : Measure (Fin n → α) := Measure.pi fun _ => ν

theorem measurable_hits {A : Set α} (hA : MeasurableSet A) :
    Measurable fun X : Fin n → α => hits X A :=
  Finset.measurable_fun_sum _ fun k _ =>
    (measurable_const.indicator hA).comp (measurable_pi_apply k)

variable (ν : Measure α) [IsProbabilityMeasure ν]

theorem integral_hits {A : Set α} (hA : MeasurableSet A) :
    ∫ X, hits X A ∂sampleLaw n ν = n * ν.real A := by
  have hi : Integrable (A.indicator fun _ => (1 : ℝ)) ν := (integrable_const 1).indicator hA
  unfold hits
  rw [integral_finsetSum _ fun k _ =>
    integrable_comp_eval (μ := fun _ : Fin n => ν) (i := k) hi]
  simp_rw [fun k : Fin n => integral_comp_eval (μ := fun _ : Fin n => ν) (i := k)
    hi.aestronglyMeasurable, integral_indicator hA]
  simp

theorem variance_hits_le {A : Set α} (hA : MeasurableSet A) :
    variance (fun X => hits X A) (sampleLaw n ν) ≤ 2 * (n * ν.real A) := by
  have hm : Measurable (A.indicator fun _ => (1 : ℝ)) := measurable_const.indicator hA
  have := variance_le_resample (n := n) ν (measurable_hits hA) (M := n)
    (fun X => by rw [abs_of_nonneg (hits_nonneg X A)]; exact hits_le X A)
    hm (H := 1) (indicator_one_nonneg A) (indicator_one_le A) (fun X k y => by
      rw [hits_update]
      have := indicator_one_nonneg A (X k)
      have := indicator_one_nonneg A y
      exact abs_le.mpr ⟨by linarith, by linarith⟩)
  rw [integral_indicator hA] at this
  simp only [integral_const, MeasurableSet.univ, measureReal_restrict_apply, univ_inter,
    smul_eq_mul, mul_one] at this
  linarith

/-- Chebyshev with a deviation measured against any upper bound t for the mean. -/
theorem TailCounts.hits_deviation {A : Set α} (hA : MeasurableSet A) {t : ℝ} (ht : 0 < t)
    (hm : n * ν.real A ≤ t) :
    sampleLaw n ν {X | t / 50 ≤ |hits X A - n * ν.real A|} ≤ ENNReal.ofReal (5000 / t) := by
  have hLp : MemLp (fun X => hits X A) 2 (sampleLaw n ν) :=
    MemLp.of_bound (measurable_hits hA).aestronglyMeasurable n
      (ae_of_all _ fun X => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hits_nonneg X A)]; exact hits_le X A)
  have := meas_ge_le_variance_div_sq hLp (c := t / 50) (by positivity)
  rw [integral_hits ν hA] at this
  refine this.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [div_le_div_iff₀ (by positivity) ht]
  have := variance_hits_le (n := n) ν hA
  nlinarith [mul_le_mul_of_nonneg_right (this.trans (mul_le_mul_of_nonneg_left hm zero_le_two)) ht.le]

omit [IsProbabilityMeasure ν] in
/-- Markov for the number of events that occur. -/
theorem count_markov {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {N : ℕ} {E : ℕ → Set Ω}
    (hE : ∀ i, MeasurableSet (E i)) {q a : ℝ} (ha : 0 < a) (hq : ∀ i < N, P (E i) ≤ ENNReal.ofReal q) :
    P {ω | a ≤ ∑ i ∈ Finset.range N, (E i).indicator (fun _ => (1 : ℝ)) ω} ≤
      ENNReal.ofReal (N * q / a) := by
  have hsub : {ω | a ≤ ∑ i ∈ Finset.range N, (E i).indicator (fun _ => (1 : ℝ)) ω} ⊆
      {ω | ENNReal.ofReal a ≤ ∑ i ∈ Finset.range N, (E i).indicator (fun _ => (1 : ℝ≥0∞)) ω} := by
    intro ω h
    refine (ENNReal.ofReal_le_ofReal h).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => indicator_one_nonneg _ _]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : ω ∈ E i <;> simp [hi]
  refine (measure_mono hsub).trans ?_
  have hm : Measurable fun ω => ∑ i ∈ Finset.range N, (E i).indicator (fun _ => (1 : ℝ≥0∞)) ω :=
    Finset.measurable_fun_sum _ fun i _ => measurable_const.indicator (hE i)
  have hM := meas_ge_le_lintegral_div (μ := P) hm.aemeasurable
    (ENNReal.ofReal_pos.mpr ha).ne' ENNReal.ofReal_ne_top
  refine hM.trans ?_
  rw [ENNReal.ofReal_div_of_pos ha]
  refine ENNReal.div_le_div_right ?_ _
  rw [lintegral_finsetSum _ fun i _ => measurable_const.indicator (hE i)]
  simp_rw [lintegral_indicator (hE _), lintegral_one, Measure.restrict_apply_univ]
  refine (Finset.sum_le_sum fun i hi => hq i (Finset.mem_range.mp hi)).trans ?_
  rw [Finset.sum_const, Finset.card_range, ENNReal.ofReal_mul (Nat.cast_nonneg N)]
  simp

/-- Events G i that only depend on the observations in W i. If each point lies in at most H of
the sets W i, the number of events that occur is concentrated. -/
theorem count_concentrated {N : ℕ} {G : ℕ → Set (Fin n → α)} {W : ℕ → Set α}
    (hG : ∀ i, MeasurableSet (G i)) (hW : ∀ i, MeasurableSet (W i))
    (hloc : ∀ i X k y, X k ∉ W i → y ∉ W i → (X ∈ G i ↔ Function.update X k y ∈ G i))
    {H v : ℝ} (hH : ∀ y, ∑ i ∈ Finset.range N, (W i).indicator (fun _ => (1 : ℝ)) y ≤ H)
    (hv : ∀ i, n * ν.real (W i) ≤ v) (hN : 0 < N)
    (hp : ∀ i, sampleLaw n ν (G i) ≤ ENNReal.ofReal (1 / 8)) :
    sampleLaw n ν {X | (N : ℝ) / 4 ≤ ∑ i ∈ Finset.range N, (G i).indicator (fun _ => (1 : ℝ)) X} ≤
      ENNReal.ofReal (128 * H * v / N) := by
  set P := sampleLaw n ν
  set Z : (Fin n → α) → ℝ := fun X => ∑ i ∈ Finset.range N, (G i).indicator (fun _ => (1 : ℝ)) X
  set h : α → ℝ := fun y => ∑ i ∈ Finset.range N, (W i).indicator (fun _ => (1 : ℝ)) y
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hZm : Measurable Z := Finset.measurable_fun_sum _ fun i _ => measurable_const.indicator (hG i)
  have hhm : Measurable h := Finset.measurable_fun_sum _ fun i _ => measurable_const.indicator (hW i)
  have hZ0 (X) : 0 ≤ Z X := Finset.sum_nonneg fun _ _ => indicator_one_nonneg _ _
  have hh0 (y) : 0 ≤ h y := Finset.sum_nonneg fun _ _ => indicator_one_nonneg _ _
  have hZN (X) : |Z X| ≤ N := by
    rw [abs_of_nonneg (hZ0 X)]
    refine (Finset.sum_le_sum fun i _ => indicator_one_le (G i) X).trans ?_
    simp
  have hdiff (X : Fin n → α) (k : Fin n) (y : α) :
      |Z X - Z (Function.update X k y)| ≤ h (X k) + h y := by
    simp only [Z, h]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    have a1 := indicator_one_nonneg (G i) X
    have a2 := indicator_one_nonneg (G i) (Function.update X k y)
    have a3 := indicator_one_le (G i) X
    have a4 := indicator_one_le (G i) (Function.update X k y)
    have b1 := indicator_one_nonneg (W i) (X k)
    have b2 := indicator_one_nonneg (W i) y
    by_cases h1 : X k ∈ W i
    · rw [indicator_of_mem h1]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    by_cases h2 : y ∈ W i
    · rw [indicator_of_mem h2]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have := hloc i X k y h1 h2
    have e : (G i).indicator (fun _ => (1 : ℝ)) X =
        (G i).indicator (fun _ => (1 : ℝ)) (Function.update X k y) := by
      by_cases hx : X ∈ G i
      · rw [indicator_of_mem hx, indicator_of_mem (this.mp hx)]
      · rw [indicator_of_notMem hx, indicator_of_notMem fun h' => hx (this.mpr h')]
    rw [e, sub_self, abs_zero]
    linarith
  have hvar := variance_le_resample ν hZm hZN hhm hh0 hH hdiff
  have hhint : n * ∫ y, h y ∂ν ≤ N * v := by
    have : ∫ y, h y ∂ν = ∑ i ∈ Finset.range N, ν.real (W i) := by
      simp only [h]
      rw [integral_finsetSum _ fun i _ => (integrable_const 1).indicator (hW i)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_indicator (hW i)]; simp
    rw [this, Finset.mul_sum]
    refine (Finset.sum_le_sum fun i _ => hv i).trans ?_
    simp
  have hH0 : 0 ≤ H := by
    rcases isEmpty_or_nonempty α with hα | ⟨⟨y⟩⟩
    · exact absurd (measure_univ (μ := ν)) (by simp [Subsingleton.elim (univ : Set α) ∅])
    · exact (hh0 y).trans (hH y)
  have hmean : ∫ X, Z X ∂P ≤ N / 8 := by
    simp only [Z]
    rw [integral_finsetSum _ fun i _ => (integrable_const 1).indicator (hG i)]
    have : ∀ i ∈ Finset.range N, ∫ X, (G i).indicator (fun _ => (1 : ℝ)) X ∂P ≤ 1 / 8 := by
      intro i _
      rw [integral_indicator (hG i)]
      simp only [integral_const, MeasurableSet.univ, measureReal_restrict_apply, univ_inter,
        smul_eq_mul, mul_one]
      exact ENNReal.toReal_le_of_le_ofReal (by norm_num) (hp i)
    refine (Finset.sum_le_sum this).trans (le_of_eq ?_)
    simp; ring
  have hLp : MemLp Z 2 P := MemLp.of_bound hZm.aestronglyMeasurable N (ae_of_all _ hZN)
  have hc := meas_ge_le_variance_div_sq hLp (c := (N : ℝ) / 8) (by positivity)
  refine (measure_mono fun X hX => ?_).trans (hc.trans (ENNReal.ofReal_le_ofReal ?_))
  · simp only [mem_ofPred_eq] at hX ⊢
    exact le_trans (by linarith) (le_abs_self _)
  · have : variance Z P ≤ 2 * H * (N * v) := by
      refine hvar.trans ?_
      have := mul_le_mul_of_nonneg_left hhint (mul_nonneg zero_le_two hH0)
      linarith
    rw [div_le_div_iff₀ (by positivity) hNR]
    nlinarith [mul_le_mul_of_nonneg_right this hNR.le]

end OracleCount
