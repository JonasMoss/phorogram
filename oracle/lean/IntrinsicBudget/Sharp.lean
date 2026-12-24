module

public import IntrinsicBudget.Mass
import Mathlib.Tactic

/-! Compact H¹ attainment with a count-selected affine trend and a hard cap. -/

open MeasureTheory Filter
open scoped Topology RealInnerProductSpace
noncomputable section
@[expose] public section
namespace OracleCount.Intrinsic.Dyadic
open GeneralPilot Budget

def affineModel (l : ℝ) : Model l where
  trend _ i := trends (2^i.val) 1
  proj _ _ := inferInstance

theorem affine_geometry (l : ℝ) {f : ℝ → ℝ} (h : H1Density f) :
    (affineModel l).Geometry h := by
  intro n hn X A B
  let i := rule n X
  refine ⟨trends (2^depth i) 0,inferInstance,?_,bias h i A B,?_⟩
  · change Resolves (trends (2^i.val) 1) (trends (2^depth i) 0) (angle i)
    rw [depth,pow_add]
    simpa [angle] using approx (N := 2^i.val) (S := 2^split i) (by positivity) (by positivity)
  intro P hp
  rw [Model.grid_paths,path_iff] at hp
  apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  exact (step_bound h X hp.1 hp.2.2).trans (fluctuation_bound h hn X)

/-- Any measurable choice among the exact residual minimizers attains
the budget curve. Only the scale selection is fixed across ties. -/
theorem every_minimizer {l : ℝ} (hl : 0 < l) {H : ∀ n, Samples n → Bins}
    (hs : (affineModel l).grid.capped.MeasurableMinimizer H) :
      (∀ n X, FreePartition (H n X) ∧ (H n X).card ≤ limitBins l n) ∧
      ∀ f : ℝ → ℝ, ∀ _h : H1Density f,
      (∀ n, Integrable (fun X => histLoss f X (H n X)) (sampleLaw f n)) ∧
      Tendsto (fun n => rate n * ∫ X, histLoss f X (H n X) ∂sampleLaw f n)
        atTop (𝓝 (budgetG f l)) ∧
      Tendsto (fun n => rate n * ∫ X, (histLoss f X (H n X) -
        budgetLoss f X (limitBins l n)) ∂sampleLaw f n) atTop (𝓝 0) := by
  obtain ⟨hv,hr⟩ := (affineModel l).every_minimizer hl hs
  exact ⟨hv,fun f h => hr f h (affine_geometry l h)⟩

/-- One rule for each positive budget multiplier works for every compact
H¹ density. Both the trend and the partition depend only on sample counts. -/
theorem attainment {l : ℝ} (hl : 0 < l) :
    ∃ H, (affineModel l).grid.capped.Minimizes (affineModel l).grid.capped.residual H ∧
      (∀ n X, FreePartition (H n X) ∧ (H n X).card ≤ limitBins l n) ∧
      ∀ f : ℝ → ℝ, ∀ _h : H1Density f,
      (∀ n, Integrable (fun X => histLoss f X (H n X)) (sampleLaw f n)) ∧
      Tendsto (fun n => rate n * ∫ X, histLoss f X (H n X) ∂sampleLaw f n)
        atTop (𝓝 (budgetG f l)) ∧
      Tendsto (fun n => rate n * ∫ X, (histLoss f X (H n X) -
        budgetLoss f X (limitBins l n)) ∂sampleLaw f n) atTop (𝓝 0) := by
  obtain ⟨H,hm⟩ := (affineModel l).grid.capped.fit
  exact ⟨H,hm,every_minimizer hl ((affineModel l).grid.capped.measurable_of_minimizes hm)⟩

end OracleCount.Intrinsic.Dyadic
