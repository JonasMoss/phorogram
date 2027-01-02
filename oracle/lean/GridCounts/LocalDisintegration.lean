module
public import GridCounts.LocalAgreement
public import Mathlib.Probability.Kernel.Disintegration.StandardBorel
import Mathlib.Tactic

/-! # From a Poisson coupling to the path used on the data

For oracle/notes/ratio-one-general.md, §4, (4.1). Disintegrate any
given coupling J of the Poisson record and a path. The probability
of any approximation failure increases by at most the mass of the
window. The independent pair has exactly the path marginal of J.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {α : Type*} [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
  {P : Measure ℝ} [IsProbabilityMeasure P] {A : Set ℝ} {n : ℕ}
  {J : Measure (LocalPoints × α)} [IsProbabilityMeasure J]

theorem local_path_transfer (hn : 0 < n) (ha : MeasurableSet A)
    (hj : J.fst = (poissonSample P n).map (localRecord A))
    {E : Set (LocalPoints × α)} (he : MeasurableSet E) :
    (((iidLaw P n).map (fun X => localRecord A (draw n X))) ⊗ₘ J.condKernel).real E ≤
      J.real E + P.real A := by
  have hm : Measurable (fun X => localRecord A (draw n X)) :=
    (measurable_localRecord ha).comp (measurable_draw n)
  have := (Measure.isProbabilityMeasure_map_iff (μ := iidLaw P n) hm.aemeasurable).mpr inferInstance
  have h (D : Set LocalPoints) (hD : MeasurableSet D) :
      |((iidLaw P n).map (fun X => localRecord A (draw n X))).real D - J.fst.real D| ≤ P.real A := by
    rw [hj,map_measureReal_apply hm hD,map_measureReal_apply (measurable_localRecord ha) hD]
    exact local_tv hn ha hD
  have ht := local_kernel_gap ((Kernel.id : Kernel LocalPoints LocalPoints) ×ₖ J.condKernel) h E he
  rw [← Measure.compProd_eq_comp_prod,← Measure.compProd_eq_comp_prod,J.disintegrate] at ht
  linarith [(abs_le.mp ht).2]

theorem singleGap.disintegrate {e : ℝ} {S : (Fin n → ℝ) → ℝ}
    (h : singleGap P n A S e) (ha : MeasurableSet A) (hs : Measurable S)
    (hj : J.fst = (poissonSample P n).map (localRecord A)) :
    ∃ L : Measure ((α × ℝ) × (α × ℝ)), IsProbabilityMeasure L ∧
      L.map Prod.fst = (J.condKernel ∥ₖ (Kernel.id : Kernel ℝ ℝ)) ∘ₘ
        ((iidLaw P n).map (fun X => (localRecord A (draw n X),S X))) ∧
      L.map Prod.snd = J.snd.prod ((iidLaw P n).map S) ∧ L.real {z | z.1 ≠ z.2} ≤ e := by
  have h' := h.coupling ha hs J.condKernel
  unfold PathAgreement at h'
  rwa [← hj,← Measure.snd_compProd J.fst J.condKernel,J.disintegrate] at h'

end OracleCount.GridCone
