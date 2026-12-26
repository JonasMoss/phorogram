module

public import RegularSecond.LineGap.Chance

/-! # Close pairs of observations, and the number of observations in the unit interval -/

open MeasureTheory Set Filter Real ProbabilityTheory
open scoped Topology BigOperators ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.LineGap

variable {f f' : ℝ → ℝ} {F : ℝ} {n : ℕ}

theorem pair_near (hμ : IsProbabilityMeasure (law1 f)) (hF : ∀ x, f x ≤ F) (hF0 : 0 ≤ F) {η : ℝ}
    {i k : Fin n} (hik : i ≠ k) :
    sampleLaw f n {X | |X i - X k| ≤ η} ≤ ENNReal.ofReal (2 * F * η) := by
  set μ := law1 f
  have hind : IndepFun (fun X : Fin n → ℝ => X i) (fun X => X k) (sampleLaw f n) :=
    (iIndepFun_pi (μ := fun _ : Fin n => μ) (X := fun _ x => x)
      fun _ => aemeasurable_id).indepFun hik
  have hm : (sampleLaw f n).map (fun X => (X i, X k)) = μ.prod μ := by
    have hs : IsProbabilityMeasure (sampleLaw f n) :=
      inferInstanceAs (IsProbabilityMeasure (Measure.pi fun _ : Fin n => μ))
    rw [(indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply i).aemeasurable
      (measurable_pi_apply k).aemeasurable).mp hind]
    congr 1
    · exact (measurePreserving_eval (fun _ : Fin n => μ) i).map_eq
    · exact (measurePreserving_eval (fun _ : Fin n => μ) k).map_eq
  have hs : MeasurableSet {p : ℝ × ℝ | |p.1 - p.2| ≤ η} :=
    measurableSet_le (measurable_fst.sub measurable_snd).norm measurable_const
  have e : {X : Fin n → ℝ | |X i - X k| ≤ η} =
      (fun X : Fin n → ℝ => (X i, X k)) ⁻¹' {p : ℝ × ℝ | |p.1 - p.2| ≤ η} := rfl
  rw [e, ← Measure.map_apply (by fun_prop) hs, hm, Measure.prod_apply hs]
  have one (x : ℝ) : μ (Prod.mk x ⁻¹' {p : ℝ × ℝ | |p.1 - p.2| ≤ η}) ≤ ENNReal.ofReal (2 * F * η) := by
    have e2 : Prod.mk x ⁻¹' {p : ℝ × ℝ | |p.1 - p.2| ≤ η} = Icc (x - η) (x + η) := by
      ext y
      simp only [mem_preimage, mem_ofPred_eq, mem_Icc, abs_le]
      constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
    rw [e2]
    change (volume.withDensity _) _ ≤ _
    rw [withDensity_apply _ measurableSet_Icc]
    calc _ ≤ ∫⁻ _ in Icc (x - η) (x + η), ENNReal.ofReal F :=
          lintegral_mono fun y => ENNReal.ofReal_le_ofReal (hF y)
      _ = _ := by
          rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc, ← ENNReal.ofReal_mul hF0]
          congr 1; ring
  calc _ ≤ ∫⁻ _, ENNReal.ofReal (2 * F * η) ∂μ := lintegral_mono one
    _ = _ := by simp

theorem not_apart_le (hμ : IsProbabilityMeasure (law1 f)) (hF : ∀ x, f x ≤ F) (hF0 : 0 ≤ F) (η : ℝ) : sampleLaw f n {X | ¬ Apart η X} ≤ ENNReal.ofReal (n ^ 2 * (2 * F * η)) := by
  classical
  have hsub : {X : Fin n → ℝ | ¬ Apart η X} ⊆
      ⋃ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter fun p => p.1 ≠ p.2,
        {X | |X p.1 - X p.2| ≤ η} := by
    intro X hX
    simp only [Apart, mem_ofPred_eq, not_forall, not_lt] at hX
    obtain ⟨i, k, hik, h⟩ := hX
    simp only [mem_iUnion, mem_ofPred_eq, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨(i, k), hik, h⟩
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
  refine (Finset.sum_le_card_nsmul _ _ _ fun p hp =>
    pair_near hμ hF hF0 (Finset.mem_filter.1 hp).2).trans ?_
  rw [nsmul_eq_mul, ENNReal.ofReal_mul (p := (n:ℝ) ^ 2) (by positivity)]
  gcongr
  have h1 : ((Finset.univ : Finset (Fin n × Fin n)).filter fun p => p.1 ≠ p.2).card ≤ n ^ 2 := by
    refine (Finset.card_filter_le _ _).trans ?_
    simp [pow_two]
  rw [show ((n:ℝ) ^ 2) = ((n ^ 2 : ℕ) : ℝ) by push_cast; rfl, ENNReal.ofReal_natCast]
  exact_mod_cast h1

/-- The number of observations in the unit interval. -/
theorem excess_likely (hf : WeakDensity f) (j : ℤ) {t : ℝ} (ht : 0 < t) :
    sampleLaw f n {Z | t ≤ |excess f j Z|} ≤ ENNReal.ofReal (n / t ^ 2) := by
  classical
  have e (Z : Fin n → ℝ) : excess f j Z = cen f (Ioc (j:ℝ) (j + 1)) Z := by
    have : (num j Z : ℝ) = ∑ i, if Z i ∈ Ioc (j:ℝ) (j + 1) then (1:ℝ) else 0 := by
      rw [Finset.sum_boole, num]
      congr 2
    rw [excess, this, pj, cen]; congr!
  simp only [e]
  refine (cen_cheb hf measurableSet_Ioc ht).trans (ENNReal.ofReal_le_ofReal ?_)
  gcongr
  refine mul_le_of_le_one_right (Nat.cast_nonneg _) ?_
  rw [← hf.mass]
  exact setIntegral_le_integral hf.integrable (.of_forall hf.nonneg)

end OracleCount.RegularSecond.LineGap
