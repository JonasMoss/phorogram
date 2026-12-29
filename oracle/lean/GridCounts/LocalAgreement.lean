module
public import GridCounts.LocalPaths
public import GridCounts.LocalSingle
public import GridCounts.LocalCoupling
import Mathlib.Tactic

/-! # Agreement of the randomized path and the slope with an independent pair

For oracle/notes/ratio-one-general.md, §4, (4.1). The kernel supplies
the path given the local points. Its law on Poisson input is the
first marginal of the ideal pair. The approximation of the Poisson
path itself is a separate question.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {α : Type*} [MeasurableSpace α] {n : ℕ} {A : Set ℝ}

def PathAgreement (P : Measure ℝ) (n : ℕ) (A : Set ℝ) (S : (Fin n → ℝ) → ℝ)
    (K : Kernel LocalPoints α) (e : ℝ) : Prop :=
  ∃ L : Measure ((α × ℝ) × (α × ℝ)), IsProbabilityMeasure L ∧
    L.map Prod.fst = (K ∥ₖ (Kernel.id : Kernel ℝ ℝ)) ∘ₘ
      ((iidLaw P n).map (fun X => (localRecord A (draw n X),S X))) ∧
    L.map Prod.snd = (K ∘ₘ (poissonSample P n).map (localRecord A)).prod ((iidLaw P n).map S) ∧
    L.real {z | z.1 ≠ z.2} ≤ e

theorem singleGap.coupling [MeasurableEq (α × ℝ)] {P : Measure ℝ} [IsProbabilityMeasure P]
    {S : (Fin n → ℝ) → ℝ} {e : ℝ} (h : singleGap P n A S e)
    (ha : MeasurableSet A) (hs : Measurable S)
    (K : Kernel LocalPoints α) [IsMarkovKernel K] : PathAgreement P n A S K e := by
  have hw : Measurable (fun X => localRecord A (draw n X)) :=
    (measurable_localRecord ha).comp (measurable_draw n)
  have := (Measure.isProbabilityMeasure_map_iff (μ := iidLaw P n)
    (hw.prodMk hs).aemeasurable).mpr inferInstance
  have := (Measure.isProbabilityMeasure_map_iff (μ := iidLaw P n) hs.aemeasurable).mpr inferInstance
  have := (Measure.isProbabilityMeasure_map_iff (μ := poissonSample P n)
    (measurable_localRecord ha).aemeasurable).mpr inferInstance
  exact local_coupling (local_path_gap (μ := iidLaw P n)
    (ν := (poissonSample P n).map (localRecord A)) hw hs h K)

theorem gaussian_window_coupling [MeasurableEq (α × ℝ)]
    {f : ℝ → ℝ} [IsProbabilityMeasure (densLaw f)] {b : ℕ → ℝ} {ζ R ε : ℝ}
    (hf : ContinuousOn f (Icc 0 1)) (hp : ∀ t ∈ Icc (0:ℝ) 1, 0 < f t)
    (hb : Tendsto b atTop (𝓝[>] 0)) (htb : Tendsto (fun n => cubeTime n * b n) atTop atTop)
    (hz : 0 < ζ) (hz' : ζ ≤ 1/4) (hR : 0 ≤ R) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ {x : ℝ} {A : Set ℝ} {χ : ℝ → ℝ},
      x ∈ Icc ζ (1-ζ) → MeasurableSet A → (∀ t ∈ A, |x-t| ≤ R/cubeTime n) →
      LocalCutoff ζ x χ → ∀ (K : Kernel LocalPoints α) [IsMarkovKernel K],
        PathAgreement (densLaw f) n A (cutSlope χ (b n) x) K ε := by
  filter_upwards [gaussian_single_window hf hp hb htb hz hz' hR he] with n hn
  intro x A χ hx ha hA hc K _
  exact (hn hx ha hA hc).coupling ha (measurable_cutSlope hc.meas _ _ _) K

end OracleCount.GridCone
