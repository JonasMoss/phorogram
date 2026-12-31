module
public import GridCounts.WindowChainEvents
import Mathlib.Tactic

/-! # Including the count in the first bin of a Poisson chain

For oracle/notes/ratio-one-general.md, §3, Lemma 2(i). The first count
is independent of the joint event for all the remaining counts. This
allows summation over the initial count without a factor for its range.
-/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

theorem poisson_chain_start {α : Type*} (μ : Measure ℝ) [IsProbabilityMeasure μ] (n : ℝ≥0)
    (left right : α → ℝ) (hits : α → ℕ) (valid : ℕ → α → α → Prop)
    (hle : ∀ a, left a ≤ right a)
    (hadj : ∀ k a b, valid k a b → right a = left b)
    {s m : ℕ} (a : α) (v : LevelChain α s m) :
    (poissonSample μ n).real ({w | countIn (Ioc (left a) (right a)) w = hits a} ∩
      chainEvent left right hits valid a v) =
    (poissonSample μ n).real {w | countIn (Ioc (left a) (right a)) w = hits a} *
      (poissonSample μ n).real (chainEvent left right hits valid a v) := by
  by_cases hv : ∀ i, valid (v i).1.val (chainState a v i.castSucc) (v i).2
  · let I := fun i : Fin (m+1) => Ioc (left (chainState a v i)) (right (chainState a v i))
    have hind := countIn_independent μ n (S := I) (fun _ => measurableSet_Ioc)
      (chainState_disjoint left right valid hle hadj a v hv)
    have hi := hind.measure_inter_preimage_eq_mul Finset.univ
      (sets := fun i => {hits (chainState a v i)}) (fun _ _ => measurableSet_singleton _)
    have he : {w | countIn (Ioc (left a) (right a)) w = hits a} ∩
        chainEvent left right hits valid a v =
        ⋂ i ∈ Finset.univ, countIn (I i) ⁻¹' {hits (chainState a v i)} := by
      ext w
      simp only [chainEvent,mem_inter_iff,mem_ofPred_eq,hv,true_and,mem_iInter,
        Finset.mem_univ,forall_const,mem_preimage,mem_singleton_iff]
      rw [Fin.forall_fin_succ]
      simp [I,chainState]
    rw [he,measureReal_def,hi,ENNReal.toReal_prod,Fin.prod_univ_succ,
      poisson_chain_product μ n left right hits valid hle hadj,chainProduct]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [poissonChainStep,ite_eq_left (hv i)]
    rfl
  · push Not at hv
    obtain ⟨i,hi⟩ := hv
    have he : chainEvent left right hits valid a v = ∅ :=
      eq_empty_of_forall_notMem fun _ hw => hi (hw i).1
    simp [he]

end OracleCount.GridCone
