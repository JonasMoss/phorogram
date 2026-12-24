/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
/- Modified: excerpt of google-deepmind/formal-papers, PaperLib/Probability/FunctionalLimit/PathConvergence.lean, reduced to the
declarations needed here. See vendor/kmt/README.md. -/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.MeasureTheory.Constructions.Projective
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Map

public section

open Filter MeasureTheory MeasurableSpace Set TopologicalSpace

open scoped ENNReal NNReal Topology

namespace ContinuousMap

section EvalFinset

variable {T E : Type*} [TopologicalSpace T] [TopologicalSpace E]

/-- Evaluate a continuous map `γ : C(T, E)` simultaneously at all points of `I : Finset T`. -/
def evalFinset (I : Finset T) (γ : C(T, E)) : I → E := fun i ↦ γ i

/-- Pointwise evaluation of `ContinuousMap.evalFinset I γ` at `i : I`. -/
@[simp, grind =]
theorem evalFinset_apply (I : Finset T) (γ : C(T, E)) (i : I) : evalFinset I γ i = γ i := by rfl

/-- `ContinuousMap.evalFinset I` is continuous from the compact-open topology on `C(T, E)` to the
product topology on `I → E`. -/
@[fun_prop]
theorem continuous_evalFinset (I : Finset T) :
    Continuous (evalFinset I : C(T, E) → (I → E)) :=
  continuous_pi fun i ↦ continuous_eval_const (i : T)

/-- `ContinuousMap.evalFinset I` is Borel-measurable into the product space `I → E`. -/
@[fun_prop]
theorem measurable_evalFinset [MeasurableSpace E] [BorelSpace E] (I : Finset T) :
    Measurable (evalFinset I : C(T, E) → (I → E)) :=
  Measurable.of_eval fun i ↦ ContinuousMap.measurable_eval (i : T)

end EvalFinset

section DenseBorel

variable {T E : Type*} [TopologicalSpace T] [SecondCountableTopology T] [LocallyCompactSpace T]
  [TopologicalSpace E] [SecondCountableTopology E] [RegularSpace E]

/-- Subtype-indexed form of `ContinuousMap.borel_eq_iSup_comap_eval_of_dense`: evaluations along a
dense subset `D ⊆ T` generate `borel C(T, E)`. -/
theorem borel_eq_iSup_subtype_comap_eval_of_dense {D : Set T} (hD : Dense D) :
    borel C(T, E) = ⨆ t : D, (borel E).comap (fun γ : C(T, E) ↦ γ t) := by
  rw [borel_eq_iSup_comap_eval_of_dense hD, iSup_subtype']

variable [mE : MeasurableSpace E] [BorelSpace E]

/-- The canonical Borel `MeasurableSpace` on `C(T, E)` equals the supremum of the evaluation
pullbacks over any dense subset `D ⊆ T`. -/
theorem measurableSpace_eq_iSup_comap_eval_of_dense {D : Set T} (hD : Dense D) :
    (ContinuousMap.measurableSpace : MeasurableSpace C(T, E)) =
      ⨆ t : D, mE.comap (fun γ : C(T, E) ↦ γ t) := by
  simp_rw [BorelSpace.measurable_eq, borel_eq_iSup_subtype_comap_eval_of_dense hD]

/-- The Borel `MeasurableSpace` on `C(T, E)` is the pullback of the product σ-algebra on `D → E`
along `Set.domRestrict D` for any dense subset `D ⊆ T`. -/
theorem measurableSpace_eq_comap_domRestrict_of_dense {D : Set T} (hD : Dense D) :
    (ContinuousMap.measurableSpace : MeasurableSpace C(T, E)) =
      MeasurableSpace.pi.comap (fun γ : C(T, E) ↦ D.domRestrict γ) := by
  rw [measurableSpace_eq_iSup_comap_eval_of_dense hD, MeasurableSpace.pi,
    MeasurableSpace.comap_iSup]
  simp_rw [MeasurableSpace.comap_comp, Function.comp_def, Set.domRestrict_apply]

/-- A map `g : Z → C(T, E)` is measurable iff all of its point evaluations along a dense subset
`D ⊆ T` are measurable. -/
theorem measurable_iff_eval_of_dense {Z : Type*} [MeasurableSpace Z] {D : Set T}
    {g : Z → C(T, E)} (hD : Dense D) :
    Measurable g ↔ ∀ t ∈ D, Measurable fun z ↦ g z t := by
  refine ⟨fun hg t _ ↦ (ContinuousMap.measurable_eval t).comp hg, fun hg ↦ ?_⟩
  rw [measurable_iff_comap_le, measurableSpace_eq_iSup_comap_eval_of_dense hD,
    MeasurableSpace.comap_iSup, iSup_le_iff]
  intro t
  rw [MeasurableSpace.comap_comp, ← measurable_iff_comap_le]
  exact hg t.val t.property

/-- A path-valued map `f : Ω → C(T, E)` is `μ`-a.e. measurable iff its point evaluations
`ω ↦ f ω t` are `μ`-a.e. measurable for every `t` in a dense subset `D ⊆ T`. -/
theorem aemeasurable_iff_eval_of_dense {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {D : Set T} {f : Ω → C(T, E)} (hD : Dense D) :
    AEMeasurable f μ ↔ ∀ t ∈ D, AEMeasurable (fun ω ↦ f ω t) μ := by
  refine ⟨fun hf t _ ↦ (ContinuousMap.measurable_eval t).comp_aemeasurable hf, fun hf ↦ ?_⟩
  rcases isEmpty_or_nonempty Ω with hΩ | ⟨⟨ω₀⟩⟩
  · exact (Measurable.of_discrete (f := f)).aemeasurable
  obtain ⟨Q, hQD, hQcount, hQdense⟩ := hD.exists_countable_dense_subset
  have : Countable Q := hQcount.to_subtype
  let g (q : Q) : Ω → E := (hf q.val (hQD q.property)).mk (fun ω ↦ f ω q.val)
  have hg_meas (q : Q) : Measurable (g q) := (hf q.val (hQD q.property)).measurable_mk
  let M (q : Q) : Set Ω := toMeasurable μ {ω | f ω q.val ≠ g q ω}
  have hM_null (q : Q) : μ (M q) = 0 :=
    (measure_toMeasurable _).trans (ae_iff.mp (hf q.val (hQD q.property)).ae_eq_mk)
  let N : Set Ω := ⋃ q : Q, M q
  have hN_meas : MeasurableSet N := MeasurableSet.iUnion fun q ↦ measurableSet_toMeasurable _ _
  have hN_null : μ N = 0 := measure_iUnion_null hM_null
  classical
  let f' : Ω → C(T, E) := fun ω ↦ if ω ∈ N then f ω₀ else f ω
  have hf'_meas : Measurable f' := by
    rw [measurable_iff_eval_of_dense hQdense]
    intro t ht
    let q : Q := ⟨t, ht⟩
    have heq : (fun ω ↦ f' ω t) = fun ω ↦ if ω ∈ N then f ω₀ t else g q ω := by
      ext ω
      by_cases hω : ω ∈ N
      · simp [f', hω]
      · have hωq : ω ∉ M q := fun hmem ↦ hω (mem_iUnion.mpr ⟨q, hmem⟩)
        have hfg : f ω t = g q ω := by
          by_contra hne
          exact hωq (subset_toMeasurable _ _ hne)
        simp [f', hω, hfg]
    rw [heq]
    exact Measurable.ite hN_meas measurable_const (hg_meas q)
  refine ⟨f', hf'_meas, ?_⟩
  filter_upwards [compl_mem_ae_iff.mpr hN_null] with ω (hω : ω ∉ N)
  simp [f', hω]

end DenseBorel

end ContinuousMap

namespace MeasureTheory.Measure

section DenseFDDUniqueness

variable {T E : Type*} [TopologicalSpace T] [SecondCountableTopology T] [LocallyCompactSpace T]
  [TopologicalSpace E] [SecondCountableTopology E] [RegularSpace E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Dense finite-dimensional uniqueness** for finite Borel measures on `C(T, E)`: if `P` is a
finite measure and `P`, `Q` have equal pushforwards under `ContinuousMap.evalFinset I` for every
finite subset `I ⊆ D` of a dense set `D ⊆ T`, then `P = Q`. -/
theorem eq_of_forall_finset_subset_dense_map_evalFinset_eq {D : Set T}
    {P Q : Measure C(T, E)} [IsFiniteMeasure P] (hD : Dense D)
    (h : ∀ I : Finset T, (↑I : Set T) ⊆ D →
      P.map (ContinuousMap.evalFinset I) = Q.map (ContinuousMap.evalFinset I)) :
    P = Q := by
  let Φ : C(T, E) → (D → E) := fun γ ↦ D.domRestrict γ
  have hΦ_meas : Measurable Φ := Measurable.of_eval fun t ↦ ContinuousMap.measurable_eval t.val
  have hmap_eq : P.map Φ = Q.map Φ := by
    have hstep (J : Finset D) : (Q.map Φ).map J.restrict = (P.map Φ).map J.restrict := by
      let I : Finset T := J.map ⟨Subtype.val, Subtype.val_injective⟩
      have hID : (↑I : Set T) ⊆ D := fun t ht ↦ by
        rcases Finset.mem_map.mp (Finset.mem_coe.mp ht) with ⟨j, -, rfl⟩; exact j.property
      let ψ : (I → E) → (J → E) := fun y j ↦ y ⟨j.val, Finset.mem_map.mpr ⟨j, j.property, rfl⟩⟩
      have hψ_meas : Measurable ψ := Measurable.of_eval fun _ ↦ measurable_pi_apply _
      have hcomp : J.restrict ∘ Φ = ψ ∘ ContinuousMap.evalFinset I := by ext γ j; simp [Φ, ψ]
      calc
        (Q.map Φ).map J.restrict
            = Q.map (J.restrict ∘ Φ) := Measure.map_map (Finset.measurable_restrict J) hΦ_meas
        _ = (Q.map (ContinuousMap.evalFinset I)).map ψ := by
          rw [hcomp, ← Measure.map_map hψ_meas (ContinuousMap.measurable_evalFinset I)]
        _ = (P.map (ContinuousMap.evalFinset I)).map ψ := by rw [h I hID]
        _ = P.map (J.restrict ∘ Φ) := by
          rw [Measure.map_map hψ_meas (ContinuousMap.measurable_evalFinset I), ← hcomp]
        _ = (P.map Φ).map J.restrict :=
          (Measure.map_map (Finset.measurable_restrict J) hΦ_meas).symm
    exact (IsProjectiveLimit.unique (P := fun J ↦ (P.map Φ).map J.restrict)
      hstep (fun _ ↦ rfl)).symm
  refine Measure.ext fun A hA ↦ ?_
  have hA_comap : MeasurableSet[MeasurableSpace.pi.comap Φ] A := by
    rwa [← ContinuousMap.measurableSpace_eq_comap_domRestrict_of_dense hD]
  obtain ⟨B, hB, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hA_comap
  rw [← Measure.map_apply hΦ_meas hB, ← Measure.map_apply hΦ_meas hB, hmap_eq]

/-- Equivalence form of dense finite-dimensional uniqueness for finite Borel measures on
`C(T, E)`. -/
theorem eq_iff_forall_finset_subset_dense_map_evalFinset_eq {D : Set T}
    {P Q : Measure C(T, E)} [IsFiniteMeasure P] (hD : Dense D) :
    P = Q ↔ ∀ I : Finset T, (↑I : Set T) ⊆ D →
      P.map (ContinuousMap.evalFinset I) = Q.map (ContinuousMap.evalFinset I) :=
  ⟨by rintro rfl _ _; rfl, eq_of_forall_finset_subset_dense_map_evalFinset_eq hD⟩

/-- Two finite Borel measures on `C(T, E)` agree iff all finite-dimensional marginals agree. -/
theorem eq_iff_forall_finset_map_evalFinset_eq {P Q : Measure C(T, E)} [IsFiniteMeasure P] :
    P = Q ↔ ∀ I : Finset T,
      P.map (ContinuousMap.evalFinset I) = Q.map (ContinuousMap.evalFinset I) := by
  simpa using eq_iff_forall_finset_subset_dense_map_evalFinset_eq (P := P) (Q := Q) dense_univ

end DenseFDDUniqueness

end MeasureTheory.Measure

namespace MeasureTheory.ProbabilityMeasure

end MeasureTheory.ProbabilityMeasure

namespace ContinuousMap

/-- When `T` is compact and pseudometrizable and `E` is Polish, `C(T, E)` with the compact-open
topology is Polish. -/
instance instPolishSpace {T E : Type*}
    [TopologicalSpace T] [CompactSpace T] [PseudoMetrizableSpace T]
    [TopologicalSpace E] [PolishSpace E] : PolishSpace C(T, E) := by
  let : PseudoMetricSpace T := pseudoMetrizableSpacePseudoMetric T
  let : MetricSpace E := completelyMetrizableMetric E
  have : CompleteSpace E := complete_completelyMetrizableMetric E
  infer_instance

end ContinuousMap

namespace MeasureTheory.ProbabilityMeasure

end MeasureTheory.ProbabilityMeasure

namespace MeasureTheory

end MeasureTheory
