import PrunedTree.Main

/-! # The event on which large counts are near their means

`Fine K f X`: if an interval has mass at least K log n / (2n), its count is between half and twice its mean, and
otherwise it has less than K log n observations. `fine_prob`: for K ≥ 100 this fails with probability at most 8 n^(-4). -/

open Set MeasureTheory Filter
noncomputable section
namespace OracleCount.PrunedTree.Flat
open GeneralPilot hiding bias
variable {n : ℕ} {K : ℝ} {f : ℝ → ℝ} {X : Fin n → ℝ} {i : ℕ × ℕ}

/-- The interval has mass at least K log n / (2n). -/
def Big (K : ℝ) (f : ℝ → ℝ) (n : ℕ) (i : ℕ × ℕ) : Prop := K * Real.log n ≤ 2 * (n * mass f i)

/-- The counts of one interval are as they should be. -/
def FineAt (K : ℝ) (f : ℝ → ℝ) (X : Fin n → ℝ) (i : ℕ × ℕ) : Prop :=
  (Big K f n i → n * mass f i ≤ 2 * (n * share X i) ∧ n * share X i ≤ 2 * (n * mass f i)) ∧
    (¬ Big K f n i → n * share X i < K * Real.log n)

/-- All counts that are used are as they should be, and all observations lie in [0,1). -/
def Fine (K : ℝ) (f : ℝ → ℝ) (X : Fin n → ℝ) : Prop :=
  (∀ k, X k ∈ Ico (0:ℝ) 1) ∧ ∀ i ∈ used n, FineAt K f X i

theorem measurableSet_fine (K : ℝ) (f : ℝ → ℝ) : MeasurableSet {X : Fin n → ℝ | Fine K f X} := by
  have e : {X : Fin n → ℝ | Fine K f X} = (⋂ k, {X | X k ∈ Ico (0:ℝ) 1}) ∩
      ⋂ i ∈ used n, {X | FineAt K f X i} := by ext X; simp [Fine]
  rw [e]
  refine (MeasurableSet.iInter fun k => measurable_pi_apply k measurableSet_Ico).inter
    (Finset.measurableSet_biInter _ fun i _ => ?_)
  have h := measurable_share (n := n) i
  by_cases hb : Big K f n i
  · simp only [FineAt, hb, true_implies, not_true_eq_false, false_implies, and_true]
    exact (measurableSet_le measurable_const ((h.const_mul _).const_mul _)).inter
      (measurableSet_le (h.const_mul _) measurable_const)
  · simp only [FineAt, hb, false_implies, not_false_eq_true, true_implies, true_and]
    exact measurableSet_lt (h.const_mul _) measurable_const

theorem exp_half : Real.exp (-(1/2)) ≤ 61/100 := by
  have h : Real.exp (-(1/2)) ^ 2 ≤ (61/100)^2 := by
    rw [← Real.exp_natCast_mul]
    have := Real.exp_neg_one_lt_d9
    norm_num at this ⊢; linarith
  exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) h

/-- The tail bound for one interval. -/
theorem fine_tail {ν : Measure ℝ} [IsProbabilityMeasure ν] {I : Set ℝ} (hI : MeasurableSet I) {l : ℝ} (hl : 0 ≤ l)
    (hK : 100 ≤ K) :
    (sampleLaw n ν).real {X | ¬ ((K * l ≤ 2 * (n * ν.real I) → n * ν.real I ≤ 2 * TailCounts.hits X I ∧
      TailCounts.hits X I ≤ 2 * (n * ν.real I)) ∧ (¬ K * l ≤ 2 * (n * ν.real I) → TailCounts.hits X I < K * l))} ≤
        2 * Real.exp (-(6*l)) := by
  have hm : 0 ≤ n * ν.real I := by positivity
  have hup := one_side (n := n) (ν := ν) hI
  set m := n * ν.real I
  have hKl : 100 * l ≤ K * l := mul_le_mul_of_nonneg_right hK hl
  have e1 := Real.exp_one_lt_d9
  have side : ∀ t a : ℝ, (Real.exp t - 1 - t) * m - a ≤ -(6*l) → (sampleLaw n ν).real
      {X | a ≤ t * (TailCounts.hits X I - m)} ≤ Real.exp (-(6*l)) := fun t a ht =>
    (hup t a).trans (Real.exp_le_exp.mpr ht)
  rw [two_mul (Real.exp _)]
  by_cases h : K * l ≤ 2 * m
  · refine (measureReal_mono (s₂ := {X | m ≤ 1 * (TailCounts.hits X I - m)} ∪
      {X | m/4 ≤ -(1/2) * (TailCounts.hits X I - m)}) fun X hX => ?_).trans ((measureReal_union_le _ _).trans
        (add_le_add (side _ _ ?_) (side _ _ ?_)))
    · simp only [h, true_implies, not_true_eq_false, false_implies, and_true, mem_ofPred_eq, not_and_or, not_le] at hX
      rcases hX with hX | hX
      · exact Or.inr (show m/4 ≤ -(1/2) * (TailCounts.hits X I - m) by linarith)
      · exact Or.inl (show m ≤ 1 * (TailCounts.hits X I - m) by linarith)
    · nlinarith
    · nlinarith [exp_half]
  · refine (measureReal_mono (s₂ := {X | K * l / 2 ≤ 1 * (TailCounts.hits X I - m)}) fun X hX => ?_).trans
        ((side _ _ ?_).trans (by linarith [Real.exp_pos (-(6*l))]))
    · simp only [h, false_implies, not_false_eq_true, true_implies, true_and, mem_ofPred_eq, not_lt] at hX
      change K * l / 2 ≤ 1 * (TailCounts.hits X I - m)
      linarith
    · nlinarith

/-- Almost surely all observations lie in [0,1). -/
theorem ae_inside (h0 : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ f x) (h1 : ∫ x in (0:ℝ)..1, f x = 1) (hf : Integrable f unitVol) :
    ∀ᵐ X ∂GeneralPilot.sampleLaw f n, ∀ k, X k ∈ Ico (0:ℝ) 1 := by
  have hP := law_prob h0 h1 hf
  rw [ae_all_iff]
  intro k
  have h2 : ∀ᵐ x ∂densLaw f, x ∈ Ico (0:ℝ) 1 := by
    refine (withDensity_absolutelyContinuous _ _).ae_le ?_
    rw [← Measure.restrict_congr_set (Ico_ae_eq_Ioc (μ := volume) (a := (0:ℝ)) (b := 1))]
    exact ae_restrict_mem measurableSet_Ico
  exact (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin n => densLaw f) (i := k)).eventually h2

/-- **The bad event** has probability at most 8 n^(-4). -/
theorem fine_prob (hn : 0 < n) (hK : 100 ≤ K) (h0 : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ f x) (h1 : ∫ x in (0:ℝ)..1, f x = 1)
    (hf : Integrable f unitVol) : (GeneralPilot.sampleLaw f n).real {X | ¬ Fine K f X} ≤ 8 / n^4 := by
  have hP := law_prob h0 h1 hf
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hl : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  let E (i : ℕ × ℕ) : Set (Fin n → ℝ) := {X | ¬ FineAt K f X i}
  have hE : ∀ i ∈ used n, (GeneralPilot.sampleLaw f n).real (E i) ≤ 2 / n^6 := by
    intro i hi
    have h := fine_tail (n := n) (ν := densLaw f) (I := Ico (bin i).1 (bin i).2) measurableSet_Ico hl hK
    rw [law_bin h0 hf (mem_used.mp hi).2] at h
    simp only [hits_share hn] at h
    have e : (2:ℝ) / n^6 = 2 * Real.exp (-(6 * Real.log n)) := by
      rw [Real.exp_neg, show 6 * Real.log n = ((6:ℕ):ℝ) * Real.log n by norm_num, Real.exp_natCast_mul,
        Real.exp_log hn0]; rfl
    rw [e]; exact h
  have hsub : ({X | ¬ Fine K f X} : Set (Fin n → ℝ)) ≤ᵐ[GeneralPilot.sampleLaw f n] ⋃ i ∈ used n, E i := by
    filter_upwards [ae_inside h0 h1 hf] with X hX h
    by_contra hc
    refine h ⟨hX, fun i hi => ?_⟩
    by_contra h3
    exact hc (mem_iUnion₂.mpr ⟨i, hi, h3⟩)
  have h2 : (GeneralPilot.sampleLaw f n).real {X | ¬ Fine K f X} ≤ (GeneralPilot.sampleLaw f n).real (⋃ i ∈ used n, E i) :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)
  refine h2.trans ((measureReal_biUnion_finset_le _ _).trans ((Finset.sum_le_sum hE).trans ?_))
  rw [Finset.sum_const, nsmul_eq_mul]
  have h3 : ((used n).card : ℝ) ≤ 4 * n^2 := by exact_mod_cast used_card hn
  refine (mul_le_mul_of_nonneg_right h3 (by positivity)).trans_eq ?_
  field_simp; norm_num

end OracleCount.PrunedTree.Flat
