module

public import Count.Blocks
import Mathlib.Tactic

/-! # Data in a region

A statistic of the data in a set A is a function that is measurable for the counts of the
measurable subsets of A. In the Poisson model the data in disjoint sets are independent. -/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.CLT

/-- The counts of all measurable subsets of A. For A = [a,b) this is `AlmostSure.regionField`. -/
abbrev countField (A : Set ℝ) : MeasurableSpace Batch :=
  MeasurableSpace.comap
    (fun w (S : {S : Set ℝ // MeasurableSet S ∧ S ⊆ A}) => countIn S.1 w) inferInstance

theorem countField_le (A : Set ℝ) : countField A ≤ (inferInstance : MeasurableSpace Batch) :=
  measurable_iff_comap_le.mp (Measurable.of_eval fun S => measurable_countIn S.2.1)

theorem countIn_field {A S : Set ℝ} (hS : MeasurableSet S) (h : S ⊆ A) :
    Measurable[countField A] (countIn S) := by
  let _ : MeasurableSpace Batch := countField A
  exact (measurable_pi_apply (⟨S, hS, h⟩ : {S : Set ℝ // MeasurableSet S ∧ S ⊆ A})).comp
    (comap_measurable
      fun (w : Batch) (S : {S : Set ℝ // MeasurableSet S ∧ S ⊆ A}) => countIn S.1 w)

theorem countField_mono {A B : Set ℝ} (h : A ⊆ B) : countField A ≤ countField B := by
  refine measurable_iff_comap_le.mp ?_
  let _ : MeasurableSpace Batch := countField B
  exact Measurable.of_eval fun S => countIn_field S.2.1 (S.2.2.trans h)

/-- A statistic of the data in A is determined by the counts in A. -/
theorem field_congr {A : Set ℝ} {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    {Φ : Batch → α} (hΦ : Measurable[countField A] Φ) {w w' : Batch}
    (h : ∀ S, MeasurableSet S → S ⊆ A → countIn S w' = countIn S w) : Φ w' = Φ w := by
  obtain ⟨D, -, hD⟩ := hΦ (measurableSet_singleton (Φ w))
  have h1 : w ∈ Φ ⁻¹' {Φ w} := rfl
  have h2 : w' ∈ Φ ⁻¹' {Φ w} := by
    rw [← hD] at h1 ⊢
    have e : (fun S : {S : Set ℝ // MeasurableSet S ∧ S ⊆ A} => countIn S.1 w') =
        fun S => countIn S.1 w := funext fun S => h S.1 S.2.1 S.2.2
    rw [mem_preimage, e]; exact h1
  exact h2

/-- The data in disjoint sets are independent in the Poisson model. -/
theorem field_iIndep (μ : Measure ℝ) [IsProbabilityMeasure μ] (r : ℝ≥0) {ι : Type*}
    {A : ι → Set ℝ} (hd : Pairwise fun i j => Disjoint (A i) (A j)) :
    iIndep (fun i => countField (A i)) (poissonSample μ r) := by
  classical
  let S (i : ι) (T : Set ℝ) : Set ℝ := if MeasurableSet T ∧ T ⊆ A i then T else ∅
  have h := independent_regions μ r (A := A) (S := S) hd
    (fun i T => by simp only [S]; split_ifs with h; exacts [h.1, .empty])
    (fun i T => by simp only [S]; split_ifs with h; exacts [h.2, empty_subset _])
  refine iIndep_of_iIndep_of_le h.iIndep fun i => ?_
  refine measurable_iff_comap_le.mp ?_
  let _ : MeasurableSpace Batch :=
    MeasurableSpace.comap (fun w T => countIn (S i T) w) inferInstance
  refine Measurable.of_eval fun T => ?_
  have h2 : (fun w => countIn T.1 w) = fun w => countIn (S i T.1) w := by
    simp only [S, ite_eq_left T.2]
  rw [h2]
  exact (measurable_pi_apply T.1).comp
    (comap_measurable (fun (w : Batch) (T : Set ℝ) => countIn (S i T) w))

theorem field_indep (μ : Measure ℝ) [IsProbabilityMeasure μ] (r : ℝ≥0) {A B : Set ℝ}
    (hd : Disjoint A B) : Indep (countField A) (countField B) (poissonSample μ r) := by
  have h := field_iIndep μ r (A := fun b : Bool => if b then A else B) (by
    intro i j hij
    cases i <;> cases j <;> simp_all [disjoint_comm])
  simpa using h.indep (i := true) (j := false) (by simp)

end OracleCount.CLT
