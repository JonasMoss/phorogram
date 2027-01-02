module
public import GridCounts.WindowChain
public import Count.Splitting
import Mathlib.Tactic

/-! # Joint probabilities along a Poisson chain

For oracle/notes/ratio-one-general.md, §3, Lemma 2(i). A state specifies
a bin and a prescribed count. Valid transitions join consecutive bins,
so the newly visited bins in a valid chain are pairwise disjoint.
The initial bin is fixed and no count is tested there.
-/

open MeasureTheory ProbabilityTheory Set
open scoped Classical NNReal
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {α : Type*} (μ : Measure ℝ) (n : ℝ≥0)
    (left right : α → ℝ) (hits : α → ℕ) (valid : ℕ → α → α → Prop)

def poissonChainStep (k : ℕ) (a b : α) : ℝ :=
  if valid k a b then (poissonSample μ n).real {w |
    countIn (Ioc (left b) (right b)) w = hits b} else 0

theorem poissonChainStep_nonneg (k : ℕ) (a b : α) :
    0 ≤ poissonChainStep μ n left right hits valid k a b := by
  unfold poissonChainStep
  split
  · exact measureReal_nonneg
  · exact le_rfl

def chainEvent {s m : ℕ} (a : α) (v : LevelChain α s m) : Set Batch :=
  {w | ∀ i, valid (v i).1.val (chainState a v i.castSucc) (v i).2 ∧
    countIn (Ioc (left (v i).2) (right (v i).2)) w = hits (v i).2}

theorem measurableSet_chainEvent {s m : ℕ} (a : α) (v : LevelChain α s m) :
    MeasurableSet (chainEvent left right hits valid a v) := by
  rw [chainEvent,ofPred_forall]
  refine MeasurableSet.iInter fun i => ?_
  by_cases h : valid (v i).1.val (chainState a v i.castSucc) (v i).2
  · simp only [h,true_and]
    exact (measurable_countIn measurableSet_Ioc) (measurableSet_singleton _)
  · simp [h]

/-- All bins in a valid chain, including its initial bin, are disjoint. -/
theorem chainState_disjoint (hle : ∀ a, left a ≤ right a)
    (hadj : ∀ k a b, valid k a b → right a = left b)
    {s m : ℕ} (a : α) (v : LevelChain α s m)
    (hv : ∀ i, valid (v i).1.val (chainState a v i.castSucc) (v i).2) :
    Pairwise fun i j => Disjoint (Ioc (left (chainState a v i)) (right (chainState a v i)))
      (Ioc (left (chainState a v j)) (right (chainState a v j))) := by
  have he (i : Fin m) : right (chainState a v i.castSucc) = left (v i).2 :=
    hadj _ _ _ (hv i)
  have hr (i : Fin m) : chainState a v i.succ = (v i).2 := by simp [chainState]
  have hm : Monotone (fun i => right (chainState a v i)) := by
    refine Fin.monotone_iff_le_succ.mpr fun i => ?_
    rw [he,hr]
    exact hle _
  have hsep {i j : Fin (m+1)} (hij : i < j) :
      right (chainState a v i) ≤ left (chainState a v j) := by
    cases j using Fin.cases with
    | zero => exact (Fin.not_lt_zero i hij).elim
    | succ j =>
      rw [hr,← he]
      exact hm (Fin.le_castSucc_iff.mpr hij)
  intro i j hij
  rcases lt_or_gt_of_ne hij with h|h
  · exact Ioc_disjoint_Ioc_of_le (hsep h)
  · exact (Ioc_disjoint_Ioc_of_le (hsep h)).symm

variable [IsProbabilityMeasure μ]

theorem poisson_chain_product (hle : ∀ a, left a ≤ right a)
    (hadj : ∀ k a b, valid k a b → right a = left b)
    {s m : ℕ} (a : α) (v : LevelChain α s m) :
    (poissonSample μ n).real (chainEvent left right hits valid a v) =
      chainProduct (poissonChainStep μ n left right hits valid) a v := by
  by_cases hv : ∀ i, valid (v i).1.val (chainState a v i.castSucc) (v i).2
  · let I := fun i : Fin m => Ioc (left (v i).2) (right (v i).2)
    have hind := countIn_independent μ n (S := I) (fun _ => measurableSet_Ioc)
      (by
        intro i j hij
        have h := chainState_disjoint left right valid hle hadj a v hv
          (show i.succ ≠ j.succ by simpa using hij)
        simpa only [chainState,Fin.cons_succ] using h)
    have hi := hind.measure_inter_preimage_eq_mul Finset.univ
      (sets := fun i => {hits (v i).2}) (fun _ _ => measurableSet_singleton _)
    have he : chainEvent left right hits valid a v =
        ⋂ i ∈ Finset.univ, countIn (I i) ⁻¹' {hits (v i).2} := by
      ext w
      simp [chainEvent,hv,I]
    rw [he,measureReal_def,hi,ENNReal.toReal_prod,chainProduct]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [poissonChainStep,ite_eq_left (hv i)]
    rfl
  · push Not at hv
    obtain ⟨i,hi⟩ := hv
    have he : chainEvent left right hits valid a v = ∅ :=
      eq_empty_of_forall_notMem fun _ hw => hi (hw i).1
    rw [he,measureReal_empty,chainProduct]
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [poissonChainStep,hi])).symm

/-- The sum includes overlaps between distinct chains with multiplicity. -/
theorem poisson_chain_mass [Fintype α] (hle : ∀ a, left a ≤ right a)
    (hadj : ∀ k a b, valid k a b → right a = left b) (a : α) (s m : ℕ) :
    ∑ v : LevelChain α s m with chainLevel v ≤ s,
      (poissonSample μ n).real (chainEvent left right hits valid a v) =
      chainMass (poissonChainStep μ n left right hits valid) a s m := by
  exact Finset.sum_congr rfl fun v _ =>
    poisson_chain_product μ n left right hits valid hle hadj a v

end OracleCount.GridCone
