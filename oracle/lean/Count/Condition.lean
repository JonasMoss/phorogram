module

public import Count.LocalTransfer
public import Count.Mixture
public import Count.Atoms

/-! Conditioning the Poisson sample on its size. Arbitrary events pay
a factor proportional to √n. Local expectations pay only a constant when
the independent complement carries at least half the expected count. -/

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal

noncomputable section
@[expose] public section
namespace OracleCount

private theorem central_pos (n : ℕ) : 0 < (poissonMeasure (n : ℝ≥0)).real {n} := by
  rw [poissonMeasure_real_singleton, NNReal.coe_natCast]
  rcases n with _ | n
  · simp
  · positivity

/-- A statistic integrable in the Poisson model is integrable on the
corresponding fixed-size sample. -/
theorem integrable_iid {μ : Measure ℝ} {n : ℕ} {X : Batch → ℝ}
    (hX : Integrable X (poissonSample μ (n : ℝ≥0))) :
    Integrable (fun x => X (draw n x)) (iidLaw μ n) := by
  have h := hX.restrict (s := {w | w.1 = n})
  have hp : poissonMeasure (n : ℝ≥0) {n} ≠ 0 :=
    (ENNReal.toReal_pos_iff.mp (central_pos n)).1.ne'
  rw [poissonSample_restrict, integrable_smul_measure hp (measure_ne_top _ _)] at h
  exact h.comp_measurable (measurable_draw n)

/-- Exact expectation on one stratum of the Poisson mixture. -/
theorem poissonSample_integral {μ : Measure ℝ} {r : ℝ≥0} {X : Batch → ℝ}
    (hX : Measurable X) (n : ℕ) :
    (∫ w in {w | w.1 = n}, X w ∂poissonSample μ r) =
      (poissonMeasure r).real {n} * ∫ x, X (draw n x) ∂iidLaw μ n := by
  rw [poissonSample_restrict, integral_smul_measure, smul_eq_mul,
    integral_map (measurable_draw n).aemeasurable hX.aestronglyMeasurable]
  rfl

/-- One uniform constant suffices for both transfers. Only the local estimate
requires information about the statistic and the complement count. -/
theorem iid_transfer (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, 0 < n →
    let P := poissonSample μ (n : ℝ≥0)
    (∀ E : Set Batch, MeasurableSet E →
      (iidLaw μ n).real (draw n ⁻¹' E) ≤ C * √n * P.real E) ∧
    ∀ (X : Batch → ℝ) (K L : Batch → ℕ) (r : ℝ≥0),
      Measurable X → Integrable X P → (∀ w, 0 ≤ X w) → Measurable K → Measurable L →
      (∀ᵐ w ∂P, w.1 = K w + L w) → P.map L = poissonMeasure r → (n:ℝ)/2 ≤ (r:ℝ) →
      IndepFun (fun w => (X w, K w)) L P →
      Integrable (fun x => X (draw n x)) (iidLaw μ n) ∧
      (∫ x, X (draw n x) ∂iidLaw μ n) ≤ C * ∫ w, X w ∂P := by
  obtain ⟨C, hC, hb⟩ := poisson_atom_bounds
  refine ⟨C, hC, ?_⟩
  intro n hn P
  obtain ⟨hlow, hupp⟩ := hb n hn
  constructor
  · intro E hE
    have hpos : 0 ≤ C := zero_le_one.trans hC
    calc
      _ ≤ C * √n * (poissonMeasure (n:ℝ≥0)).real {n} * (iidLaw μ n).real (draw n ⁻¹' E) :=
        le_mul_of_one_le_left measureReal_nonneg hlow
      _ = C * √n * P.real (E ∩ {w | w.1 = n}) := by rw [mul_assoc, poissonSample_event hE]
      _ ≤ _ := mul_le_mul_of_nonneg_left (measureReal_mono inter_subset_left) (by positivity)
  · intro X K L r hx hiX hx0 hk hl hs hlaw hr hind
    have hbound (k : ℕ) : P.real {w | L w = k} ≤ C * (poissonMeasure (n:ℝ≥0)).real {n} := by
      have h := hupp r hr k
      rwa [← hlaw, measureReal_def, Measure.map_apply hl (measurableSet_singleton k)] at h
    have h := local_integral_transfer measurable_size hk hl hs hx hiX hx0 hbound hind n
    rw [poissonSample_integral hx, mul_comm C, mul_assoc] at h
    exact ⟨integrable_iid hiX, le_of_mul_le_mul_left h (central_pos n)⟩

end OracleCount
