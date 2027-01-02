module

public import PseudoRegular.ThinGamma
public import PseudoRegular.ThinTiling
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}

/-- The same two limiting constants work for every realization of Brownian motion. -/
theorem thinRate_tendsto (h : IsBrownianReal W P) (r : Bool) :
    Tendsto (thinRate W P r) atTop (𝓝 (thinGamma r)) := by
  obtain ⟨_,ht⟩ := thinRate_tiling h r
  exact (thinGamma_of_tiling h ht).1

theorem thinGamma_error (h : IsBrownianReal W P) (r : Bool) :
    ∃ C, ∀ D : ℝ, 1 ≤ D → |thinGamma r - thinRate W P r D| ≤ C / Real.sqrt D := by
  obtain ⟨C,ht⟩ := thinRate_tiling h r
  exact ⟨C,(thinGamma_of_tiling h ht).2⟩

theorem thinGamma_margins (h : IsBrownianReal W P) :
    thinGamma false/2 + fiveMass h false/56 ≤ thinGamma true ∧
    thinGamma true + fiveMass h true/56 ≤ thinGamma false :=
  let hb := thinGamma_bounds_of_tiling h (thinRate_tiling h)
  ⟨hb.1,hb.2.1⟩

/-- Strict separation of the universal Brownian thinning rates. The
construction of the underlying Brownian motion is included. -/
theorem thinGamma_strict :
    0 < thinGamma false ∧ thinGamma false / 2 < thinGamma true ∧ thinGamma true < thinGamma false :=
  (thinGamma_bounds_of_tiling canonical_brownian (thinRate_tiling canonical_brownian)).2.2

theorem thinGamma_ratio :
    1/2 < thinGamma true / thinGamma false ∧ thinGamma true / thinGamma false < 1 := by
  obtain ⟨hp,hl,hr⟩ := thinGamma_strict
  exact ⟨(lt_div_iff₀ hp).mpr (by linarith), (div_lt_one hp).mpr hr⟩

theorem thinRate_separation (h : IsBrownianReal W P) :
    ∃ a b : ℝ, Tendsto (thinRate W P true) atTop (𝓝 a) ∧
      Tendsto (thinRate W P false) atTop (𝓝 b) ∧ b/2 < a ∧ a < b :=
  ⟨thinGamma true,thinGamma false,thinRate_tendsto h true,
    thinRate_tendsto h false,thinGamma_strict.2⟩

end OracleCount.PseudoRegular
