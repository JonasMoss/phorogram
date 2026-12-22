module

public import Count.FieldIndep
public import Count.Splitting

/-! Independence from the outside count. Cells inside a window may overlap
and may belong to different resolutions. -/

open MeasureTheory ProbabilityTheory Set Complex
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
@[expose] public section
namespace OracleCount

open scoped Classical

theorem size_partition (A : Set ℝ) (w : Batch) :
    w.1 = countIn A w + countIn Aᶜ w := by
  unfold countIn
  rw [← Finset.sum_add_distrib]
  calc
    _ = ∑ _ : Fin w.1, (1:ℕ) := by simp
    _ = _ := by
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h : w.2 i ∈ A <;> simp [h]

/-- Independence of the entire count field inside A from the outside total. -/
theorem indep_complement (μ : Measure ℝ) [IsProbabilityMeasure μ] (r : ℝ≥0)
    {ι : Type*} {A : Set ℝ} {S : ι → Set ℝ} (ha : MeasurableSet A)
    (hs : ∀ i, MeasurableSet (S i)) (hsub : ∀ i, S i ⊆ A) :
    IndepFun (fun w i => countIn (S i) w) (countIn Aᶜ) (poissonSample μ r) := by
  apply indep_counts_of_char (fun i => measurable_countIn (hs i)) (measurable_countIn ha.compl)
  intro s t u
  let f := countTest (fun i : ↥s => S i) t
  let g := Aᶜ.indicator fun _ => u
  have hf : Measurable f := measurable_countTest (S := fun i : ↥s => S i) (fun i => hs i) t
  have hg : Measurable g := measurable_const.indicator ha.compl
  have hadd : phase (fun x => f x + g x) = fun x => phase f x + phase g x := by
    funext x
    by_cases hx : x ∈ A
    · have : g x = 0 := indicator_of_notMem (not_not.mpr hx) _
      simp [phase,this]
    · have : f x = 0 := Finset.sum_eq_zero fun i _ =>
        indicator_of_notMem (fun h => hx (hsub i h)) _
      simp [phase,this]
  have h₁ (w : Batch) : (∑ i : ↥s, (countIn (S i) w:ℝ)*t i) = ∑ k, f (w.2 k) :=
    countTest_sum (fun i : ↥s => S i) t w
  have h₂ (w : Batch) : (countIn Aᶜ w:ℝ)*u = ∑ k, g (w.2 k) := sum_countIn _ _ _
  simp_rw [h₁,h₂, ← Finset.sum_add_distrib]
  rw [poissonSample_char μ r (f := fun x => f x + g x) (hf.add hg),poissonSample_char μ r hf,poissonSample_char μ r hg,
    hadd, integral_add (phase_integrable hf) (phase_integrable hg), mul_add, Complex.exp_add]

end OracleCount
