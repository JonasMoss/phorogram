module
public import GridCounts.CostData
public import GridCounts.CostWindow
public import GridCounts.CostSlope
import Mathlib.Tactic

/-! # One event for the sample and randomized window path

For oracle/notes/ratio-one-general.md, §5, Step 1, (5.1).
Combine the strong approximation and a bad sample event. Outside a
null set the strict-left and right-closed counts agree on the grid.
-/

open Real Set MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open KernelSlope

variable {f : ℝ → ℝ} [IsProbabilityMeasure (densLaw f)] {n : ℕ} {l r C δ ε : ℝ}
  {J : Measure (LocalPoints × WindowPath l r)} [IsProbabilityMeasure J]

theorem StrongWindow.cost_event (h : StrongWindow f n l r C δ ε J)
    (hf : H1Density f) (hn : 0 < n) (hl : 0 ≤ l) (hr : r ≤ 1)
    (a G : ℝ) {bad : Set (Fin n → ℝ)} (hb : MeasurableSet bad) :
    ∃ E, MeasurableSet E ∧ (stepData f n J).real E ≤ ε + (iidLaw (densLaw f) n).real bad ∧
      ∀ z : (Fin n → ℝ) × WindowPath l r, z ∉ E → z.1 ∉ bad ∧
        EqOn (leftCDF z.1) (observedMass n (draw n z.1)) (latticeSites a (1/G)) ∧
        MassClose 0 (cubeTime n*(r-l)) (C*log (n:ℝ)/cubeTime n)
          (stepMass (cubeTime n) l (leftCDF z.1))
          (stepMass (cubeTime n) l (stepGaussian f (cubeTime n) z.2)) := by
  obtain ⟨E,hE,hp,he⟩ := h.data_close hf hn hl hr
  let μ := iidLaw (densLaw f) n
  let V := {X : Fin n → ℝ | ¬ EqOn (leftCDF X) (observedMass n (draw n X)) (latticeSites a (1/G))}
  have hv : μ V = 0 := step_budget_ae f n a G
  let B := bad ∪ toMeasurable μ V
  have hB : MeasurableSet B := hb.union (measurableSet_toMeasurable _ _)
  have hμ : μ.real B ≤ μ.real bad := by
    refine (measureReal_union_le _ _).trans ?_
    simp [Measure.real,measure_toMeasurable,hv]
  refine ⟨E ∪ Prod.fst ⁻¹' B,hE.union (hB.preimage measurable_fst),
    (measureReal_union_le _ _).trans (add_le_add hp ?_),?_⟩
  · rw [← map_measureReal_apply measurable_fst hB,← Measure.fst,stepData_fst]
    exact hμ
  · intro z hz
    have h' : z.1 ∉ B := fun h => hz (Or.inr h)
    exact ⟨fun h => h' (Or.inl h),by_contra fun h =>
      h' (Or.inr (subset_toMeasurable μ V h)),he z (fun h => hz (Or.inl h))⟩

end OracleCount.GridCone
