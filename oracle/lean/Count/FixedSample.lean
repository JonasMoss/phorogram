module

public import Count.WindowRecord
public import Count.LocalEnvelope

/-! Transfer to observations drawn from the linear density. Window endpoints
are expressed in probability coordinates. A window of physical length d in
[0,T] has probability length b = d/T and expected count nb = T²d. -/

open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal ENNReal
noncomputable section
@[expose] public section
namespace OracleCount

def sampleTimes (n : ℕ) (x : Fin n → ℝ) : Batch := draw n (fun i => cdf (x i))

theorem measurable_sampleTimes (n : ℕ) : Measurable (sampleTimes n) :=
  (measurable_draw n).comp (Measurable.of_eval fun i =>
    continuous_cdf.measurable.comp (measurable_pi_apply i))

theorem sampleTimes_law (n : ℕ) :
    (iidLaw linearLaw n).map (sampleTimes n) = (iidLaw uniformTime n).map (draw n) := by
  have hm : Measurable (fun x : Fin n → ℝ => fun i => cdf (x i)) := by fun_prop
  change (iidLaw linearLaw n).map (draw n ∘ (fun x i => cdf (x i))) = _
  rw [← Measure.map_map (measurable_draw n) hm, iidLaw, linearLaw_pi_map_cdf]
  rfl

/-- The whole ordered vector in probability coordinates has the law of
the Poisson configuration on its size-n stratum, after normalization. -/
theorem sampleTimes_slice (n : ℕ) :
    (poissonSample uniformTime n).restrict {w | w.1 = n} =
      poissonMeasure (n:ℝ≥0) {n} • (iidLaw linearLaw n).map (sampleTimes n) := by
  rw [poissonSample_restrict,sampleTimes_law]

/-- This applies to a simultaneous assertion even when its universal
quantifier over curves does not define a measurable set. -/
theorem ae_sampleTimes {n : ℕ} (hn : 0 < n) {p : Batch → Prop}
    (h : ∀ᵐ w ∂poissonSample uniformTime n, p w) :
    ∀ᵐ x ∂iidLaw linearLaw n, p (sampleTimes n x) := by
  have hp : poissonMeasure (n:ℝ≥0) {n} ≠ 0 :=
    (ENNReal.toReal_pos_iff.mp (poissonMeasure_real_singleton_pos n (by positivity : 0 < (n:ℝ≥0)))).1.ne'
  have h' := ae_restrict_of_ae (s := {w : Batch | w.1 = n}) h
  rw [sampleTimes_slice, Measure.ae_ennreal_smul_measure_iff hp] at h'
  exact ae_of_ae_map (measurable_sampleTimes n).aemeasurable h'

/-- A global failure probability pays at most the reciprocal central mass. -/
theorem fixed_sample_failure :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, 0 < n → ∀ E : Set Batch, MeasurableSet E →
      (iidLaw linearLaw n).real (sampleTimes n ⁻¹' E) ≤
        C * √n * (poissonSample uniformTime n).real E := by
  obtain ⟨C,hC,h⟩ := iid_transfer uniformTime
  refine ⟨C,hC,fun n hn E hE => ?_⟩
  have he : (iidLaw linearLaw n).real (sampleTimes n ⁻¹' E) =
      (iidLaw uniformTime n).real (draw n ⁻¹' E) := by
    rw [measureReal_def,measureReal_def, ← Measure.map_apply (measurable_sampleTimes _) hE,
      sampleTimes_law, Measure.map_apply (measurable_draw _) hE]
  exact he.trans_le ((h n hn).1 E hE)

/-- Fourth moment uniform in n, the position and the length of the window.
One envelope handles all curves and radii on the same fixed-size sample. -/
theorem fixed_sample_envelope :
    ∃ M : ℝ, ∀ n : ℕ, 0 < n → ∀ a b ε : ℝ, 0 ≤ a → 0 < b → a+b ≤ 1 → b ≤ 1/2 →
      0 < ε → ε ≤ 1 → (n:ℝ)*b = 1/ε^2 →
    ∃ Q : (Fin n → ℝ) → ℝ, Measurable Q ∧ (∀ x, 1 ≤ Q x) ∧
      Integrable (fun x => Q x ^ 4) (iidLaw linearLaw n) ∧
      (∫ x, Q x ^ 4 ∂iidLaw linearLaw n) ≤ M ∧
      ∀ᵐ x ∂iidLaw linearLaw n, ∀ u, HasEnergyOn u 0 1 1 → ∀ d ∈ Icc ε 1,
        tubeMass ε (windowJumps a b (sampleTimes n x)) u d ≤ Q x * d := by
  obtain ⟨C,hC,h⟩ := iid_transfer uniformTime
  refine ⟨C * Tube.momentBound 12 tubeFactor 4, ?_⟩
  intro n hn a b ε ha hb hab hhalf he he' hr
  have hmesh := window_mesh_laws (n:ℝ≥0) ha hb hab he he' (by simpa using hr)
  obtain ⟨Q,hQ,hQ1,hi,h4,hiL,hall⟩ := local_envelope hmesh
    (fun _ _ ht => windowJumps_mem hb ht) (windowRecord_measurable hmesh)
    (windowField_count a b) (windowField_cells a b) (windowRecord_indep n a hb)
  let A := Ioc a (a+b)
  have hA : MeasurableSet A := measurableSet_Ioc
  obtain ⟨hi',h4'⟩ := (h n hn).2 (fun w => Q w ^ 4) (countIn A) (countIn Aᶜ) _
    (hQ.pow_const 4) hi (by intro w; positivity) (measurable_countIn hA)
    (measurable_countIn hA.compl) (ae_of_all _ (size_partition A))
    (countIn_law uniformTime n hA.compl) (outside_rate n ha hb hab hhalf) hiL
  refine ⟨fun x => Q (sampleTimes n x), hQ.comp (measurable_sampleTimes _), fun _ => hQ1 _,
    ?_, ?_, ae_sampleTimes hn hall⟩
  · have hm := hQ.pow_const 4
    have hi'' : Integrable (fun w => Q w ^ 4) ((iidLaw linearLaw n).map (sampleTimes n)) := by
      rw [sampleTimes_law, integrable_map_measure hm.aestronglyMeasurable
        (measurable_draw _).aemeasurable]
      exact hi'
    exact hi''.comp_measurable (measurable_sampleTimes n)
  · rw [← integral_map (measurable_sampleTimes n).aemeasurable (hQ.pow_const 4).aestronglyMeasurable,
      sampleTimes_law, integral_map (measurable_draw _).aemeasurable (hQ.pow_const 4).aestronglyMeasurable]
    exact h4'.trans (mul_le_mul_of_nonneg_left h4 (zero_le_one.trans hC))

end OracleCount
