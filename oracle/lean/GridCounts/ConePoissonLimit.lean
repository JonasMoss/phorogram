module
public import GridCounts.ConeDonsker
public import GridCounts.ConePoissonSteps
public import GridCounts.ConeClock
public import GridCounts.ConeWindowLaw
import Mathlib.Tactic

/-! # The compensated unit-rate Poisson walk on a trial window

For oracle/notes/ratio-one-general.md, §3, Lemma 1. A mesh step in
the intensity clock has Poisson mean one. Its centered count has variance
one. The law of the interpolated walk converges to the law of a Brownian
window, including deterministic time and height changes.
-/

open Set MeasureTheory ProbabilityTheory Real Filter
open scoped NNReal Topology
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

local notation "Path" => C(unitInterval, ℝ)
local notation "Clock" => C(unitInterval, unitInterval)

def poissonWalkLaw (m : ℕ) : ProbabilityMeasure Path :=
  (poissonStepsLaw.map (donskerWalk m poissonStep)).toProbabilityMeasure

theorem poisson_donsker :
    Tendsto poissonWalkLaw atTop (𝓝 (wienerMeasure 1)) := by
  obtain ⟨hi,hid,h₂,h₀,hv⟩ := poissonStep_facts
  exact donsker_tendsto hi hid h₂ h₀ hv

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
  {m : ℕ → ℕ} {c : ℕ → ℝ} {D : ℝ}

theorem poisson_clock_limit (h : IsBrownianReal W P) (hD : 0 < D)
    (hm : Tendsto m atTop atTop) {τ : ℕ → Clock}
    (ht : Tendsto τ atTop (𝓝 (ContinuousMap.id unitInterval)))
    (hc : Tendsto c atTop (𝓝 √D)) :
    Tendsto (fun n => (poissonWalkLaw (m n)).map (fun f => c n • f.comp (τ n)))
      atTop (𝓝 (windowProb h D)) := by
  rw [windowProb_eq_wiener h hD]
  exact clock_tendsto (poisson_donsker.comp hm) ht hc

/-- A count has normalized height c. The variance over m complete
units of intensity is m c². -/
theorem poisson_walk_limit (h : IsBrownianReal W P) (hD : 0 < D)
    (hm : Tendsto m atTop atTop) (hc : ∀ᶠ n in atTop, 0 ≤ c n)
    (hv : Tendsto (fun n => c n ^ 2 * m n) atTop (𝓝 D)) :
    Tendsto (fun n => (poissonWalkLaw (m n)).map (fun f => (c n * √(m n:ℝ)) • f))
      atTop (𝓝 (windowProb h D)) := by
  have ht : Tendsto (fun n => c n * √(m n:ℝ)) atTop (𝓝 √D) := by
    refine hv.sqrt.congr' ?_
    filter_upwards [hc] with n hn
    exact (Real.sqrt_mul (sq_nonneg (c n)) _).trans (by rw [Real.sqrt_sq hn])
  simpa only [ContinuousMap.comp_id] using
    poisson_clock_limit h hD hm (τ := fun _ => ContinuousMap.id _) tendsto_const_nhds ht

end OracleCount.GridCone
