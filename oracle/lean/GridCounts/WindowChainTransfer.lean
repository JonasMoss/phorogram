module
public import GridCounts.WindowChainTransferLocal
public import GridCounts.WindowChainEvents
import Mathlib.Tactic

/-! # Chain event sums for independent observations

For oracle/notes/ratio-one-general.md, §3, Lemma 2(i). Each labelled
chain tests only the counts inside the window. The transfer costs a
single constant, independent of the number of bins and the level budget.
-/

open MeasureTheory Set
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.CLT

theorem chainEvent_countField {α : Type*} {left right : α → ℝ} {S : Set ℝ}
    (hsub : ∀ x, Ioc (left x) (right x) ⊆ S) (hits : α → ℕ)
    (valid : ℕ → α → α → Prop) (a : α) {s m : ℕ} (v : LevelChain α s m) :
    MeasurableSet[countField S] (chainEvent left right hits valid a v) := by
  let _ : MeasurableSpace Batch := countField S
  rw [chainEvent,ofPred_forall]
  refine MeasurableSet.iInter fun i => ?_
  by_cases h : valid (v i).1.val (chainState a v i.castSucc) (v i).2
  · simp only [h,true_and]
    exact (countIn_field measurableSet_Ioc (hsub _)) (measurableSet_singleton _)
  · simp [h]

/-- Transfer the sum of all chain probabilities in a window with mass
at most one half. The starting state is fixed. -/
theorem chainEvent_iid_transfer (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, 0 < n →
      ∀ {α : Type} [Fintype α] {left right : α → ℝ} {A B : ℝ},
        μ.real (Ioc A B) ≤ 1/2 → (∀ x, Ioc (left x) (right x) ⊆ Ioc A B) →
        ∀ (hits : α → ℕ) (valid : ℕ → α → α → Prop) (a : α) (s m : ℕ),
          (∑ v : LevelChain α s m with chainLevel v ≤ s,
            (iidLaw μ n).real (draw n ⁻¹' chainEvent left right hits valid a v)) ≤
          C * ∑ v : LevelChain α s m with chainLevel v ≤ s,
            (poissonSample μ n).real (chainEvent left right hits valid a v) := by
  obtain ⟨C,hC,h⟩ := countField_iid_transfer μ
  refine ⟨C,hC,?_⟩
  intro n hn α _ left right A B hp hsub hits valid a s m
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun v _ => h n hn measurableSet_Ioc hp _
    (chainEvent_countField hsub hits valid a v)

end OracleCount.GridCone
