module
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
public import Mathlib.MeasureTheory.Measure.DiracProba
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.Tactic

/-! # Time changes of a weakly convergent family of paths

For oracle/notes/ratio-one-general.md, §3, Lemma 1. A deterministic
clock that converges uniformly to the identity can be absorbed into
the weak limit. The amplitude can vary along the same sequence.
-/

open Set Filter MeasureTheory
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

local notation "Path" => C(unitInterval, ℝ)
local notation "Clock" => C(unitInterval, unitInterval)

/-- Adjoin the deterministic clock and amplitude as a point mass, then
apply one fixed continuous map to the joint laws. -/
theorem clock_tendsto {ν : ℕ → ProbabilityMeasure Path} {μ : ProbabilityMeasure Path}
    {τ : ℕ → Clock} {c : ℕ → ℝ} {c₀ : ℝ}
    (hν : Tendsto ν atTop (𝓝 μ)) (hτ : Tendsto τ atTop (𝓝 (ContinuousMap.id unitInterval)))
    (hc : Tendsto c atTop (𝓝 c₀)) :
    Tendsto (fun n => (ν n).map (fun f => c n • f.comp (τ n))) atTop
      (𝓝 (μ.map (fun f => c₀ • f))) := by
  let F := fun p : Path × Clock × ℝ => p.2.2 • p.1.comp p.2.1
  have hF : Continuous F :=
    continuous_snd.snd.smul (continuous_fst.compCM continuous_snd.fst)
  have he (P : ProbabilityMeasure Path) (q : Clock × ℝ) :
      (P.prod (diracProba q)).map F = P.map (fun f => q.2 • f.comp q.1) := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_prod,
      diracProba,ProbabilityMeasure.coe_mk,Measure.prod_dirac,
      Measure.map_map hF.measurable measurable_prodMk_right]
    rfl
  have hp := (continuous_diracProba.tendsto _).comp (hτ.prodMk_nhds hc)
  have hj := (ProbabilityMeasure.continuous_prod.tendsto _).comp (hν.prodMk_nhds hp)
  have h := (ProbabilityMeasure.continuous_map hF).tendsto _ |>.comp hj
  simpa only [Function.comp_def,he,ContinuousMap.comp_id] using h

end OracleCount.GridCone
