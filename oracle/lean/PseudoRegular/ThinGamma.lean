module

public import PseudoRegular.FiveRate
public import PseudoRegular.ThinRateLaw
public import PseudoRegular.DyadicPath
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}

/-- Brownian thinning per unit time with Lebesgue initial measure.
True charges a unit per run and false charges a unit per bin. -/
def thinGamma (r : Bool) : ℝ :=
  limUnder atTop (thinRate (fun t x => DyadicPath.path x t) preLaw r)

theorem thinGamma_eq_limit (h : IsBrownianReal W P) {r : Bool} {x : ℝ}
    (ht : Tendsto (thinRate W P r) atTop (𝓝 x)) : thinGamma r = x :=
  (thinRate_tendsto_congr h canonical_brownian ht).limUnder_eq

theorem thinGamma_of_tiling (h : IsBrownianReal W P) {r : Bool} {C : ℝ}
    (ht : TilingEstimate (thinRate W P r) C) :
    Tendsto (thinRate W P r) atTop (𝓝 (thinGamma r)) ∧
      ∀ D : ℝ, 1 ≤ D → |thinGamma r - thinRate W P r D| ≤ C / Real.sqrt D := by
  obtain ⟨x,hx,hD⟩ := ht.rate
  rw [thinGamma_eq_limit h hx]
  exact ⟨hx,hD⟩

theorem thinGamma_bounds_of_tiling (h : IsBrownianReal W P)
    (ht : ∀ r, ∃ C, TilingEstimate (thinRate W P r) C) :
    thinGamma false/2 + fiveMass h false/56 ≤ thinGamma true ∧
    thinGamma true + fiveMass h true/56 ≤ thinGamma false ∧
    0 < thinGamma false ∧ thinGamma false/2 < thinGamma true ∧ thinGamma true < thinGamma false := by
  obtain ⟨a,b,ha,hb,hc⟩ := five_separation h
    (fun r _ hd => thinCost_levelSet_integrable h r hd) ht
  rw [thinGamma_eq_limit h ha,thinGamma_eq_limit h hb]
  norm_num at hc
  exact hc

end OracleCount.PseudoRegular
