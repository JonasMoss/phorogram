import MenuOrder.Stay

/-! # A change of measure for walks with integer steps

The steps are y(N) for a natural number N. If the law κ' of N has the density w with respect to the
law κ, the chance that the walk stays above zero and that the product of the weights is at least
1/C is, under κ, at most C times the chance to stay above zero under κ' (`tilt_stay`). -/

open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace OracleCount.MenuOrder

/-- The walk from x with steps y(n 0), …, y(n (m-1)) stays ≥ 0. -/
def Stays (y : ℕ → ℝ) {m : ℕ} (x : ℝ) (n : Fin m → ℕ) : Prop :=
  ∀ k ≤ m, 0 ≤ x + ∑ i : Fin m, if i.val < k then y (n i) else 0

theorem stays_cons (y : ℕ → ℝ) {m : ℕ} (x : ℝ) (n : Fin (m+1) → ℕ) :
    Stays y x n ↔ 0 ≤ x ∧ Stays y (x + y (n 0)) (fun i : Fin m => n i.succ) := by
  constructor
  · intro h
    refine ⟨by simpa using h 0 (by omega), fun k hk => ?_⟩
    have := h (k+1) (by omega)
    rw [Fin.sum_univ_succ] at this
    simpa [add_assoc] using this
  · rintro ⟨h0, h⟩ k hk
    cases k with
    | zero => simpa using h0
    | succ k =>
      have := h k (by omega)
      rw [Fin.sum_univ_succ]
      simpa [add_assoc] using this

variable {κ κ' : Measure ℕ} [IsProbabilityMeasure κ] [IsProbabilityMeasure κ'] {w : ℕ → ℝ≥0∞}
  {y : ℕ → ℝ}

theorem tilt_int (hw : κ' = κ.withDensity w) (hy : Integrable (fun n => y n) κ') (m : ℕ) (x : ℝ) :
    ∫⁻ n : Fin m → ℕ, {n | Stays y x n}.indicator (fun n => ∏ i, w (n i)) n
      ∂Measure.pi (fun _ => κ) = ENNReal.ofReal (stay (κ'.map y) m x) := by
  have hym : Measurable y := measurable_from_nat
  have hp : IsProbabilityMeasure (κ'.map y) := (Measure.isProbabilityMeasure_map_iff hym.aemeasurable).2 inferInstance
  have hi : Integrable (fun y => y) (κ'.map y) :=
    (integrable_map_measure aestronglyMeasurable_id hym.aemeasurable).2 hy
  induction m generalizing x with
  | zero =>
    rw [lintegral_unique]
    by_cases h : 0 ≤ x <;> simp [Stays, stay, h, indicator]
  | succ m ih =>
    have e := (measurePreserving_piFinSuccAbove (fun _ : Fin (m+1) => κ) 0).symm
    rw [← e.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)]
    rw [lintegral_prod _ (Measurable.of_discrete.aemeasurable)]
    have h1 (a : ℕ) (n : Fin m → ℕ) :
        {n : Fin (m+1) → ℕ | Stays y x n}.indicator (fun n => ∏ i, w (n i))
          ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m+1) => ℕ) 0).symm (a, n)) =
        (if 0 ≤ x then w a else 0) *
          {n | Stays y (x + y a) n}.indicator (fun n => ∏ i, w (n i)) n := by
      have h2 : ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m+1) => ℕ) 0).symm (a, n)) =
          Fin.cons a n := by
        simp [MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv]
      rw [h2]
      by_cases h : 0 ≤ x
      · by_cases h' : Stays y (x + y a) n
        · rw [indicator_of_mem (by exact (stays_cons y x _).2 ⟨h, by simpa using h'⟩),
            indicator_of_mem (by exact h'), ite_eq_left h, Fin.prod_univ_succ]
          simp
        · rw [indicator_of_notMem (by
            intro h3; exact h' (by simpa using ((stays_cons y x _).1 h3).2)),
            indicator_of_notMem (by exact h'), mul_zero]
      · rw [indicator_of_notMem (by
          intro h3; exact h ((stays_cons y x _).1 h3).1), ite_eq_right h, zero_mul]
    simp only [h1]
    have h3 (a : ℕ) : ∫⁻ n : Fin m → ℕ, (if 0 ≤ x then w a else 0) *
          {n | Stays y (x + y a) n}.indicator (fun n => ∏ i, w (n i)) n
          ∂Measure.pi (fun j => κ) =
        w a * (if 0 ≤ x then ENNReal.ofReal (stay (κ'.map y) m (x + y a)) else 0) := by
      rw [lintegral_const_mul _ Measurable.of_discrete, ih]
      split_ifs <;> simp
    refine (lintegral_congr fun a => h3 a).trans ?_
    obtain ⟨s1, s2, s3⟩ := stay_facts (ν := κ'.map y) hi m
    have h5 := lintegral_withDensity_eq_lintegral_mul κ (f := w) Measurable.of_discrete
      (g := fun a => if 0 ≤ x then ENNReal.ofReal (stay (κ'.map y) m (x + y a)) else 0)
      Measurable.of_discrete
    refine h5.symm.trans ?_
    rw [← hw]
    simp only [stay]
    split_ifs with h
    · have h4 := mono_int (ν := κ'.map y) s1 (K := 1) (fun x => by
        rw [abs_of_nonneg (s2 x)]; linarith [s3 x, abs_nonneg x]) hi x
      rw [ofReal_integral_eq_lintegral_ofReal h4 (ae_of_all _ fun y => s2 _),
        lintegral_map (by
          exact (s1.measurable.comp (measurable_const_add x)).ennreal_ofReal) hym]
    · simp

/-- The change of measure. -/
theorem tilt_stay (hw : κ' = κ.withDensity w) (hy : Integrable (fun n => y n) κ') (m : ℕ) (x : ℝ)
    {C : ℝ} (hC : 0 ≤ C) :
    (Measure.pi fun _ : Fin m => κ).real
      {n | Stays y x n ∧ 1 ≤ ENNReal.ofReal C * ∏ i, w (n i)} ≤ C * stay (κ'.map y) m x := by
  have hym : Measurable y := measurable_from_nat
  have hp : IsProbabilityMeasure (κ'.map y) := (Measure.isProbabilityMeasure_map_iff hym.aemeasurable).2 inferInstance
  have hi : Integrable (fun y => y) (κ'.map y) :=
    (integrable_map_measure aestronglyMeasurable_id hym.aemeasurable).2 hy
  have h0 := (stay_facts (ν := κ'.map y) hi m).2.1 x
  rw [measureReal_def]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  rw [ENNReal.ofReal_mul hC, ← tilt_int hw hy m x, ← lintegral_const_mul _ Measurable.of_discrete,
    ← lintegral_indicator_one (MeasurableSet.of_discrete)]
  refine lintegral_mono fun n => ?_
  by_cases h : Stays y x n ∧ 1 ≤ ENNReal.ofReal C * ∏ i, w (n i)
  · rw [indicator_of_mem (by exact h), indicator_of_mem (by exact h.1)]; exact h.2
  · rw [indicator_of_notMem (by exact h)]; exact zero_le

end OracleCount.MenuOrder
