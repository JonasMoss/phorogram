module

public import RegularSecond.Shared.Cells

/-! # The loss of a histogram

The loss is bias plus noise, and also a finite sum over the sample. -/

open MeasureTheory Set
open scoped BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond

variable {h a : ℝ} {f f' : ℝ → ℝ} {j : ℤ} {n : ℕ} {X : Fin n → ℝ}

/-- The squared error of the bin averages. -/
def bias (f : ℝ → ℝ) (h a : ℝ) : ℝ := ∫ x, (f x - avg f h a x) ^ 2

/-- The squared distance of the histogram to its mean. -/
def noise {n : ℕ} (f : ℝ → ℝ) (h a : ℝ) (X : Fin n → ℝ) : ℝ := ∫ x, (hist h a X x - avg f h a x) ^ 2

theorem bias_nonneg (f : ℝ → ℝ) (h a : ℝ) : 0 ≤ bias f h a := integral_nonneg fun _ => sq_nonneg _

theorem noise_nonneg (f : ℝ → ℝ) (h a : ℝ) (X : Fin n → ℝ) : 0 ≤ noise f h a X :=
  integral_nonneg fun _ => sq_nonneg _

theorem loss_nonneg (f : ℝ → ℝ) (h a : ℝ) (X : Fin n → ℝ) : 0 ≤ loss f h a X :=
  integral_nonneg fun _ => sq_nonneg _

theorem count_eq_sum (h a : ℝ) (X : Fin n → ℝ) (j : ℤ) :
    (count h a X j : ℝ) = ∑ i, if bin h a (X i) = j then (1:ℝ) else 0 := by
  simp [count]

/-- A sum over bins, weighted by counts, is a sum over the sample. -/
theorem hasSum_count (h a : ℝ) (X : Fin n → ℝ) (u : ℤ → ℝ) :
    HasSum (fun j => (count h a X j : ℝ) * u j) (∑ i, u (bin h a (X i))) := by
  have h1 : (fun j => (count h a X j : ℝ) * u j) =
      fun j => ∑ i, if j = bin h a (X i) then u (bin h a (X i)) else 0 := by
    ext j
    rw [count_eq_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hj : bin h a (X i) = j
    · simp [hj]
    · simp [hj, Ne.symm hj]
  rw [h1]
  exact hasSum_sum fun i _ => hasSum_ite_eq _ _

theorem hasSum_count_one (h a : ℝ) (X : Fin n → ℝ) :
    HasSum (fun j => (count h a X j : ℝ)) n := by
  simpa using hasSum_count h a X fun _ => 1

theorem count_le (h a : ℝ) (X : Fin n → ℝ) (j : ℤ) : count h a X j ≤ n := by
  simpa [count] using Finset.card_filter_le (Finset.univ : Finset (Fin n)) _

theorem memLp_hist (hh : 0 < h) (X : Fin n → ℝ) : MemLp (hist h a X) 2 volume := by
  refine memLp_step hh (G := fun j => count h a X j / (n * h)) ?_
  have := (hasSum_count h a X fun j => count h a X j / (n * h) ^ 2).summable
  refine this.congr fun j => ?_
  ring

theorem integral_hist (hh : 0 < h) (hn : 0 < n) (X : Fin n → ℝ) :
    Integrable (hist h a X) ∧ ∫ x, hist h a X x = 1 := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have h1 := (hasSum_count_one h a X).div_const (n * h)
  have hi : Integrable (hist h a X) :=
    integrable_step hh (G := fun j => count h a X j / (n * h)) (by
      refine h1.summable.congr fun j => (abs_of_nonneg (by positivity)).symm)
  refine ⟨hi, (hasSum_step (a := a) hh (G := fun j => count h a X j / (n * h)) hi).unique ?_⟩
  have := h1.mul_left h
  rwa [show h * (n / (n * h)) = 1 by field_simp] at this

/-- **Loss is bias plus noise.** -/
theorem loss_eq (hh : 0 < h) (hf : MemLp f 2 volume) (X : Fin n → ℝ) :
    loss f h a X = bias f h a + noise f h a X :=
  step_pythagoras hh (G := fun j => count h a X j / (n * h)) (memLp_hist hh X) hf

theorem noise_eq_tsum (hh : 0 < h) (hf : MemLp f 2 volume) (X : Fin n → ℝ) :
    HasSum (fun j => h * (count h a X j / (n * h) - mass f h a j / h) ^ 2) (noise f h a X) :=
  hasSum_step (a := a) hh (G := fun j => (count h a X j / (n * h) - mass f h a j / h) ^ 2)
    ((memLp_hist hh X).sub (memLp_avg hh hf)).integrable_sq

theorem bias_eq (hh : 0 < h) (hf : MemLp f 2 volume) :
    bias f h a = (∫ x, f x ^ 2) - (∑' j, mass f h a j ^ 2) / h := by
  have h1 := step_pythagoras (a := a) hh (G := fun _ => 0) MemLp.zero hf
  simp only [zero_sub, neg_sq] at h1
  rw [bias, h1, ← integral_avg_sq hh hf]
  field_simp
  ring

/-- The loss as a finite sum over the sample. -/
theorem loss_eq_sum (hh : 0 < h) (hf : MemLp f 2 volume) (X : Fin n → ℝ) :
    loss f h a X = (∫ x, f x ^ 2) +
      ((∑ i, ∑ k, if bin h a (X k) = bin h a (X i) then (1:ℝ) else 0) / (n ^ 2 * h) -
        2 * (∑ i, mass f h a (bin h a (X i))) / (n * h)) := by
  have h1 := noise_eq_tsum (a := a) hh hf X
  have h2 := (hasSum_count h a X fun j => count h a X j).div_const ((n:ℝ) ^ 2 * h)
  have h3 := ((hasSum_count h a X (mass f h a)).mul_left 2).div_const ((n:ℝ) * h)
  have h4 := (summable_mass_sq (a := a) hh hf).hasSum.div_const h
  have h5 := h1.unique (((h2.sub h3).add h4).congr_fun fun j => by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp; field_simp
    · field_simp; ring)
  rw [loss_eq hh hf, bias_eq hh hf, h5]
  simp only [count_eq_sum]
  ring

/-- A density with a square and no slope. -/
structure WeakDensity (f : ℝ → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ f x
  integrable : Integrable f
  mass : ∫ x, f x = 1
  sq : MemLp f 2 volume
  measurable : Measurable f
  bdd : ∀ l r, BddAbove (f '' Icc l r)

namespace WeakDensity
variable (hf : WeakDensity f)
include hf

theorem isProbability :
    IsProbabilityMeasure (volume.withDensity fun x => ENNReal.ofReal (f x)) := by
  constructor
  rw [withDensity_apply _ .univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hf.integrable (.of_forall hf.nonneg), hf.mass,
    ENNReal.ofReal_one]

theorem isProbability_sample (n : ℕ) : IsProbabilityMeasure (sampleLaw f n) := by
  have := hf.isProbability
  unfold sampleLaw
  infer_instance

theorem law_real {s : Set ℝ} (hs : MeasurableSet s) :
    (volume.withDensity fun x => ENNReal.ofReal (f x)).real s = ∫ x in s, f x := by
  rw [measureReal_def, withDensity_apply _ hs,
    ← ofReal_integral_eq_lintegral_ofReal hf.integrable.integrableOn (.of_forall hf.nonneg),
    ENNReal.toReal_ofReal (setIntegral_nonneg hs fun x _ => hf.nonneg x)]

theorem integral_law (u : ℝ → ℝ) :
    ∫ x, u x ∂(volume.withDensity fun x => ENNReal.ofReal (f x)) = ∫ x, f x * u x := by
  rw [integral_withDensity_eq_integral_toReal_smul
    (hf.measurable.ennreal_ofReal) (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp [ENNReal.toReal_ofReal, hf.nonneg]

end WeakDensity

variable (hf : Density f f')
include hf

theorem Density.continuous : Continuous f := by
  have h1 : f = fun y => f 0 + ∫ t in (0:ℝ)..y, f' t := by
    ext y; rw [← hf.ftc 0 y]; ring
  rw [h1]
  refine continuous_const.add (intervalIntegral.continuous_primitive (fun u v => ?_) 0)
  exact ((hf.slope.locallyIntegrable one_le_two).integrableOn_isCompact
    isCompact_uIcc).intervalIntegrable

theorem Density.weak : WeakDensity f :=
  ⟨hf.nonneg, hf.integrable, hf.mass, hf.sq, hf.continuous.measurable,
    fun _ _ => (isCompact_Icc.image hf.continuous).bddAbove⟩

theorem Density.isProbability :
    IsProbabilityMeasure (volume.withDensity fun x => ENNReal.ofReal (f x)) := hf.weak.isProbability

theorem Density.isProbability_sample (n : ℕ) : IsProbabilityMeasure (sampleLaw f n) :=
  hf.weak.isProbability_sample n

theorem Density.law_real {s : Set ℝ} (hs : MeasurableSet s) :
    (volume.withDensity fun x => ENNReal.ofReal (f x)).real s = ∫ x in s, f x := hf.weak.law_real hs

theorem Density.integral_law (u : ℝ → ℝ) :
    ∫ x, u x ∂(volume.withDensity fun x => ENNReal.ofReal (f x)) = ∫ x, f x * u x :=
  hf.weak.integral_law u

end OracleCount.RegularSecond
