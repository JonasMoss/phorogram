module

public import Mathlib.MeasureTheory.Group.Prod
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic

/-! # Overlap of two positive-volume sets after independent translation

The translation law must charge every set of positive Haar measure,
as for a positive Gaussian density.
-/

open MeasureTheory Set
open scoped ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

variable {G : Type*} [AddGroup G] [MeasurableSpace G] [MeasurableAdd₂ G]
  {μ ν : Measure G} [SFinite μ] [Measure.IsAddLeftInvariant μ] {A B : Set G}

private theorem overlap_set (hA : MeasurableSet A) (hB : MeasurableSet B) :
    MeasurableSet {p : G × G | p.1 ∈ A ∧ p.1 + p.2 ∈ B} :=
  (measurable_fst hA).inter ((measurable_fst.add measurable_snd) hB)

theorem measurable_overlap (μ : Measure G) [SFinite μ]
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    Measurable fun z => μ (A ∩ ((fun x => x + z) ⁻¹' B)) :=
  measurable_measure_prodMk_right (overlap_set hA hB)

theorem lintegral_overlap (μ : Measure G) [SFinite μ] [Measure.IsAddLeftInvariant μ]
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    (∫⁻ z, μ (A ∩ ((fun x => x + z) ⁻¹' B)) ∂μ) = μ A * μ B := by
  let S := {p : G × G | p.1 ∈ A ∧ p.1 + p.2 ∈ B}
  have hs : MeasurableSet S := overlap_set hA hB
  calc
    _ = (μ.prod μ) S := (Measure.prod_apply_symm hs).symm
    _ = ∫⁻ x, A.indicator (fun _ => μ B) x ∂μ := by
      rw [Measure.prod_apply hs]
      refine lintegral_congr fun x => ?_
      by_cases hx : x ∈ A
      · rw [indicator_of_mem hx, show Prod.mk x ⁻¹' S = (fun y => x + y) ⁻¹' B by
          ext y; simp [S, hx]]
        exact measure_preimage_add μ x B
      · rw [indicator_of_notMem hx, show Prod.mk x ⁻¹' S = ∅ by ext y; simp [S, hx],
          measure_empty]
    _ = _ := by rw [lintegral_indicator hA, setLIntegral_const, mul_comm]

theorem positive_overlap (hA : MeasurableSet A) (hB : MeasurableSet B)
    (ha : 0 < μ A) (hb : 0 < μ B) (hν : μ ≪ ν) :
    0 < ν {z | 0 < μ (A ∩ ((fun x => x + z) ⁻¹' B))} := by
  by_contra! hn
  have hz := hν (nonpos_iff_eq_zero.mp hn)
  have he : (fun z => μ (A ∩ ((fun x => x + z) ⁻¹' B))) =ᵐ[μ] 0 := by
    simpa [Filter.EventuallyEq, ae_iff, pos_iff_ne_zero] using hz
  have hh := (lintegral_eq_zero_iff (measurable_overlap μ hA hB)).mpr he
  rw [lintegral_overlap μ hA hB] at hh
  exact (ENNReal.mul_pos ha.ne' hb.ne').ne' hh

/-- Translating by an arbitrary fixed offset in addition to the noise
does not affect positivity. -/
theorem positive_overlap_shift (hA : MeasurableSet A) (hB : MeasurableSet B)
    (ha : 0 < μ A) (hb : 0 < μ B) (hν : μ ≪ ν) (c : G) :
    0 < ν {z | 0 < μ (A ∩ ((fun x => x + (c + z)) ⁻¹' B))} := by
  have hp := positive_overlap hA hB ha hb (Measure.AbsolutelyContinuous.rfl : μ ≪ μ)
  rw [← measure_preimage_add μ c] at hp
  exact pos_iff_ne_zero.mpr fun he => hp.ne' (hν he)

/-- The two random sets may come from separate path segments. The shift c
may depend on both segments. The noise z comes from the gap between them. -/
theorem positive_overlap_prod {Ω Ψ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ψ]
    {P : Measure Ω} {Q : Measure Ψ} [SFinite Q] [SFinite ν]
    {U : Ω → Set G} {V : Ψ → Set G}
    (hU : ∀ ω, MeasurableSet (U ω)) (hV : ∀ ψ, MeasurableSet (V ψ))
    (hu : 0 < P {ω | 0 < μ (U ω)}) (hv : 0 < Q {ψ | 0 < μ (V ψ)})
    (hν : μ ≪ ν) (c : Ω × Ψ → G) :
    0 < ((P.prod Q).prod ν) {p | 0 < μ (U p.1.1 ∩
      ((fun x => x + (c p.1 + p.2)) ⁻¹' V p.1.2))} := by
  by_contra! hn
  have hz := Measure.measure_ae_null_of_prod_null (nonpos_iff_eq_zero.mp hn)
  have hp : 0 < (P.prod Q) ({ω | 0 < μ (U ω)} ×ˢ {ψ | 0 < μ (V ψ)}) := by
    rw [Measure.prod_prod]
    exact ENNReal.mul_pos hu.ne' hv.ne'
  apply hp.ne'
  rw [← nonpos_iff_eq_zero]
  refine le_trans (measure_mono ?_) (le_of_eq (ae_iff.mp hz))
  intro p h
  exact (positive_overlap_shift (hU p.1) (hV p.2) h.1 h.2 hν (c p)).ne'

open ProbabilityTheory
open scoped NNReal

variable {ι : Type*} [Fintype ι]

/-- Independent nondegenerate Gaussian increments have a joint density,
even for unequal gap lengths. -/
theorem gap_density (m : ι → ℝ) {v : ι → ℝ≥0} (hv : ∀ i, v i ≠ 0) :
    (Measure.pi fun i => gaussianReal (m i) (v i)) =
      volume.withDensity (fun x : ι → ℝ =>
        ENNReal.ofReal (∏ i, gaussianPDFReal (m i) (v i) (x i))) := by
  let d := fun i => gaussianPDFReal (m i) (v i)
  have hd (i : ι) : Integrable (d i) volume := integrable_gaussianPDFReal _ _
  have hn (i : ι) (x : ℝ) : 0 ≤ d i x := gaussianPDFReal_nonneg _ _ _
  refine Measure.pi_eq fun s hs => ?_
  have hs1 : MeasurableSet (Set.pi univ s) := MeasurableSet.univ_pi hs
  rw [withDensity_apply _ hs1]
  have hi : Integrable (fun x : ι → ℝ => ∏ i, d i (x i)) volume := Integrable.fintype_prod hd
  rw [← ofReal_integral_eq_lintegral_ofReal hi.restrict
    (Filter.Eventually.of_forall fun _ => Finset.prod_nonneg fun i _ => hn i _)]
  rw [volume_pi, Measure.restrict_pi_pi, integral_fintype_prod_eq_prod d,
    ENNReal.ofReal_prod_of_nonneg (fun i _ => integral_nonneg (hn i))]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [gaussianReal_apply _ (hv i)]
  exact ofReal_integral_eq_lintegral_ofReal (hd i).restrict (Filter.Eventually.of_forall (hn i))

/-- Null sets coincide in both directions. The first implication gives
positive overlap for separated subcubes, the second excludes hits of null images. -/
theorem gap_equivalent (m : ι → ℝ) {v : ι → ℝ≥0} (hv : ∀ i, v i ≠ 0) :
    volume ≪ (Measure.pi fun i => gaussianReal (m i) (v i)) ∧
    (Measure.pi fun i => gaussianReal (m i) (v i)) ≪ volume := by
  rw [gap_density m hv]
  refine ⟨withDensity_absolutelyContinuous' ?_ ?_, withDensity_absolutelyContinuous _ _⟩
  · exact (Finset.measurable_prod _ fun i _ =>
      (measurable_gaussianPDFReal (m i) (v i)).comp
        (measurable_pi_apply i)).ennreal_ofReal.aemeasurable
  · exact Filter.Eventually.of_forall fun x => (ENNReal.ofReal_pos.mpr
      (Finset.prod_pos fun i _ => gaussianPDFReal_pos _ _ _ (hv i))).ne'

end OracleCount.PseudoRegular
