module
public import GridCounts.PathPair
public import GridCounts.CostData
import Mathlib.Probability.Independence.Basic
import Mathlib.Tactic

/-! # Drawing all window paths on a common sample

For oracle/notes/ratio-one-general.md, §5, Step 4. Given the sample, draw
the paths independently from the conditional laws given their local records.
A single window recovers the law of Step 1. Each distinct pair, together
with any scores computed from the sample, has the law used in Lemma 4.
-/

open MeasureTheory ProbabilityTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {ι : Type*} [Fintype ι] {l r : ι → ℝ}
  (f : ℝ → ℝ) [IsProbabilityMeasure (densLaw f)] (n : ℕ)
  (J : ∀ i, Measure (LocalPoints × WindowPath (l i) (r i))) [∀ i, IsProbabilityMeasure (J i)]

/-- The conditional product of the path laws, with possibly different path spaces. -/
def jointStepKernel : Kernel (Fin n → ℝ) (∀ i, WindowPath (l i) (r i)) where
  toFun X := Measure.pi fun i =>
    (J i).condKernel (localRecord (Ico (l i) (r i)) (draw n X))
  measurable' := by
    refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
      generateFrom_pi.symm isPiSystem_pi ?_
    rintro _ ⟨s,hs,rfl⟩
    simp only [Measure.pi_pi]
    exact Finset.measurable_fun_prod _ fun i _ =>
      ((J i).condKernel.measurable_coe (hs i (mem_univ i))).comp
        ((measurable_localRecord measurableSet_Ico).comp (measurable_draw n))

instance jointStepKernel_markov : IsMarkovKernel (jointStepKernel n J) where
  isProbabilityMeasure _ := Measure.pi.instIsProbabilityMeasure _

/-- One fixed-size sample, retaining a path for every window. -/
def jointStepData : Measure ((Fin n → ℝ) × (∀ i, WindowPath (l i) (r i))) :=
  iidLaw (densLaw f) n ⊗ₘ jointStepKernel n J

instance jointStepData_prob : IsProbabilityMeasure (jointStepData f n J) := by
  unfold jointStepData
  infer_instance

theorem jointStepData_sample :
    MeasurePreserving Prod.fst (jointStepData f n J) (iidLaw (densLaw f) n) :=
  ⟨measurable_fst,Measure.fst_compProd _ _⟩

theorem jointStepData_window (i : ι) :
    MeasurePreserving (fun z => (z.1,z.2 i)) (jointStepData f n J) (stepData f n (J i)) := by
  have hm : Measurable (Function.eval i : (∀ i, WindowPath (l i) (r i)) → _) :=
    measurable_pi_apply i
  refine ⟨measurable_fst.prodMk (hm.comp measurable_snd),?_⟩
  change (jointStepData f n J).map (Prod.map id (Function.eval i)) = _
  rw [jointStepData,← Measure.compProd_map hm,stepData]
  congr 1
  ext X : 1
  rw [Kernel.map_apply _ hm,Kernel.comap_apply]
  exact (measurePreserving_eval (fun i => (J i).condKernel
    (localRecord (Ico (l i) (r i)) (draw n X))) i).map_eq

private theorem jointStepKernel_pair {i j : ι} (hij : i ≠ j) (X : Fin n → ℝ) :
    (jointStepKernel n J X).map (fun Z =>
      ((localRecord (Ico (l i) (r i)) (draw n X),Z i),
       (localRecord (Ico (l j) (r j)) (draw n X),Z j))) =
    (recordKernel (J i) ∥ₖ recordKernel (J j))
      (windowPair (Ico (l i) (r i)) (Ico (l j) (r j)) X) := by
  let D := fun k => localRecord (Ico (l k) (r k)) (draw n X)
  let μ := fun k => (J k).condKernel (D k)
  let Y := fun k (Z : ∀ i, WindowPath (l i) (r i)) => (D k,Z k)
  have hm (k : ι) : Measurable (Y k) := measurable_const.prodMk (measurable_pi_apply k)
  have hi : iIndepFun Y (Measure.pi μ) :=
    iIndepFun_pi (X := fun k => Prod.mk (D k)) (fun _ => measurable_prodMk_left.aemeasurable)
  have hy (k : ι) : (Measure.pi μ).map (Y k) = recordKernel (J k) (D k) := by
    rw [recordKernel,Kernel.prod_apply,Kernel.id_apply,Measure.dirac_prod]
    exact (Measure.map_map measurable_prodMk_left (measurable_pi_apply k)).symm.trans
      (congrArg (Measure.map (Prod.mk (D k))) (measurePreserving_eval μ k).map_eq)
  have h := (hi.indepFun hij).map_prod_eq_prod_map_map
    (hm i).aemeasurable (hm j).aemeasurable
  rw [hy i,hy j] at h
  have hrecord (k : ι) : IsMarkovKernel (recordKernel (J k)) := by
    unfold recordKernel
    infer_instance
  rw [Kernel.parallelComp_apply]
  exact h

theorem jointStepData_pair {i j : ι} (hij : i ≠ j)
    {S : (Fin n → ℝ) → ScorePair} (hs : Measurable S) :
    (jointStepData f n J).map (fun z =>
      (((localRecord (Ico (l i) (r i)) (draw n z.1),z.2 i),
        (localRecord (Ico (l j) (r j)) (draw n z.1),z.2 j)),S z.1)) =
      ((recordKernel (J i) ∥ₖ recordKernel (J j)) ∥ₖ (Kernel.id : Kernel ScorePair ScorePair)) ∘ₘ
        ((iidLaw (densLaw f) n).map (fun X =>
          (windowPair (Ico (l i) (r i)) (Ico (l j) (r j)) X,S X))) := by
  have hm (k : ι) : Measurable (fun z : (Fin n → ℝ) × (∀ i, WindowPath (l i) (r i)) =>
      (localRecord (Ico (l k) (r k)) (draw n z.1),z.2 k)) :=
    ((measurable_localRecord measurableSet_Ico).comp
      ((measurable_draw n).comp measurable_fst)).prodMk ((measurable_pi_apply k).comp measurable_snd)
  have h := ((hm i).prodMk (hm j)).prodMk (hs.comp measurable_fst)
  simp only [Function.comp_apply] at h
  let K := (recordKernel (J i) ∥ₖ recordKernel (J j)) ∥ₖ (Kernel.id : Kernel ScorePair ScorePair)
  ext E he
  rw [jointStepData,Measure.map_apply h he,Measure.compProd_apply (he.preimage h),
    Measure.bind_apply he K.aemeasurable,lintegral_map (K.measurable_coe he)
      ((measurable_windowPair measurableSet_Ico measurableSet_Ico).prodMk hs)]
  apply lintegral_congr
  intro X
  unfold K
  rw [Kernel.parallelComp_apply,Kernel.id_apply,Measure.prod_dirac,
    Measure.map_apply measurable_prodMk_right he]
  dsimp only
  rw [← jointStepKernel_pair n J hij X]
  rw [Measure.map_apply ((measurable_const.prodMk (measurable_pi_apply i)).prodMk
    (measurable_const.prodMk (measurable_pi_apply j))) (he.preimage measurable_prodMk_right)]
  rfl

end OracleCount.GridCone
