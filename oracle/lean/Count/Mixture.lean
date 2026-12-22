module

public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.Independence.CharacteristicFunction
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.MeasureTheory.Integral.Pi

/-! A finite Poisson process built as a mixture of iid samples.
The sample is ordered within each stratum, so conditioning recovers even
non-symmetric sample statistics. -/

open MeasureTheory ProbabilityTheory Set Complex
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
@[expose] public section
namespace OracleCount

/-- Sample size paired with the ordered locations. -/
abbrev Batch := Σ n : ℕ, Fin n → ℝ

def draw (n : ℕ) (x : Fin n → ℝ) : Batch := ⟨n,x⟩

def iidLaw (μ : Measure ℝ) (n : ℕ) := Measure.pi (fun _ : Fin n => μ)

instance {μ : Measure ℝ} [IsProbabilityMeasure μ] {n : ℕ} :
    IsProbabilityMeasure (iidLaw μ n) := by unfold iidLaw; infer_instance

theorem measurable_draw (n : ℕ) : Measurable (draw n) :=
  measurable_iff_le_map.mpr (iInf_le _ n)

theorem measurable_batch {α : Type*} [MeasurableSpace α] {f : Batch → α}
    (h : ∀ n, Measurable (fun x => f (draw n x))) : Measurable f := by
  intro s hs
  exact MeasurableSpace.measurableSet_iInf.mpr fun n => h n hs

theorem measurable_size : Measurable (fun w : Batch => w.1) :=
  measurable_batch fun _ => measurable_const

def poissonSample (μ : Measure ℝ) (r : ℝ≥0) : Measure Batch :=
  Measure.sum fun n => poissonMeasure r {n} • (iidLaw μ n).map (draw n)

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {r : ℝ≥0}

instance : IsProbabilityMeasure (poissonSample μ r) := by
  constructor
  rw [poissonSample, Measure.sum_apply _ MeasurableSet.univ]
  simp only [smul_apply, smul_eq_mul, Measure.map_apply (measurable_draw _) .univ,
    preimage_univ, measure_univ, mul_one]
  simpa using (lintegral_countable' (μ := poissonMeasure r) (fun _ => (1:ℝ≥0∞))).symm

/-- Exact restriction to one stratum, including its normalizing constant. -/
theorem poissonSample_restrict (μ : Measure ℝ) (r : ℝ≥0) (n : ℕ) :
    (poissonSample μ r).restrict {w | w.1 = n} =
      poissonMeasure r {n} • (iidLaw μ n).map (draw n) := by
  ext E hE
  have hs : MeasurableSet {w : Batch | w.1 = n} := measurable_size (measurableSet_singleton _)
  rw [Measure.restrict_apply hE, poissonSample, Measure.sum_apply _ (hE.inter hs),
    tsum_eq_single n]
  · rw [smul_apply, smul_apply, Measure.map_apply (measurable_draw _) (hE.inter hs),
      Measure.map_apply (measurable_draw _) hE]
    simp [preimage_inter,draw]
  · intro k hk
    rw [smul_apply, Measure.map_apply (measurable_draw _) (hE.inter hs)]
    simp [preimage_inter,draw,hk]

theorem poissonSample_size (μ : Measure ℝ) [IsProbabilityMeasure μ] (r : ℝ≥0) :
    (poissonSample μ r).map (fun w => w.1) = poissonMeasure r := by
  apply Measure.ext_of_singleton
  intro n
  have h := congrArg (fun ν : Measure Batch => ν univ) (poissonSample_restrict μ r n)
  rw [Measure.map_apply measurable_size (measurableSet_singleton n)]
  change (poissonSample μ r) {w | w.1 = n} = _
  simpa [Measure.restrict_apply, Measure.map_apply (measurable_draw _) .univ] using h

omit [IsProbabilityMeasure μ] in
theorem ae_poissonSample {p : Batch → Prop} (hp : MeasurableSet {w | p w})
    (h : ∀ n, ∀ᵐ x ∂iidLaw μ n, p (draw n x)) : ∀ᵐ w ∂poissonSample μ r, p w := by
  rw [poissonSample, Measure.ae_sum_iff]
  intro n
  exact Measure.ae_smul_measure ((ae_map_iff (measurable_draw n).aemeasurable hp).mpr (h n)) _

omit [IsProbabilityMeasure μ] in
/-- Recover the exact iid law on the size-n slice. -/
theorem poissonSample_event {E : Set Batch} (hE : MeasurableSet E) (n : ℕ) :
    (poissonSample μ r).real (E ∩ {w | w.1 = n}) =
      (poissonMeasure r).real {n} * (iidLaw μ n).real (draw n ⁻¹' E) := by
  rw [measureReal_def, ← Measure.restrict_apply hE, poissonSample_restrict, smul_apply,
    smul_eq_mul, Measure.map_apply (measurable_draw _) hE, ENNReal.toReal_mul]
  rfl

end OracleCount
