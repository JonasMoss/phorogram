module

public import RegularSecond.Share.Rows
public import RegularSecond.Share.List
public import RegularSecond.AIC.Example

/-! # The shares for the density 1/2+x -/

open Filter Real
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond
open AIC.LogScore

/-- Hindsight, biased cross-validation, leave-one-out cross-validation and the spline rule for the
density 1/2+x. -/
theorem ramp_shares : HasShare ramp (fun _ => 1) (fun {_} m X => lossAt ramp m X) 1 ∧
    HasShare ramp (fun _ => 1) (fun {_} m X => lagCrit 1 bcvWeights 10 m X) (3 / √10) ∧
    HasShare ramp (fun _ => 1) (@AIC.lscv) (-(√13 / 7)) ∧
    HasShare ramp (fun _ => 1)
      (fun {n} m X => splineCrit ⌈1 * (n:ℝ) ^ (1 / 4 : ℝ)⌉₊ m X) 1 := by
  refine ⟨hindsight_share ramp_density, biased_cv_share ramp_density, ?_,
    spline_share ramp_density one_pos⟩
  have h := cv_share ramp_density
  have e : -1 / √(1 + 3 * slopeRatio ramp fun _ => 1) = -(√13 / 7) := by
    rw [← AIC.ramp_constant, AIC.deviation, neg_div]
  rwa [e] at h

/-- The hypotheses of `plug_in_share` can be met: the geometric list, and the exact value of
$\int f'^2$ as the estimate. -/
theorem ramp_plug_in {ε : ℝ} (hε : 0 < ε) : Likely ramp fun n X => ∀ m ∈ geometricList n,
    (∀ s ∈ geometricList n, |(m:ℝ) - (slopeEnergy (fun _ => 1) * n / 6) ^ (1 / 3 : ℝ)| ≤
      |(s:ℝ) - (slopeEnergy (fun _ => 1) * n / 6) ^ (1 / 3 : ℝ)|) →
    |(unitRisk ramp n - lossAt ramp m X) / unitScale ramp (fun _ => 1) n| ≤ ε := by
  refine plug_in_share ramp_density geometric_coarse
    (A := fun _ => slopeEnergy fun _ => 1) (fun δ hδ => ?_) hε
  refine (likely_inside ramp_density.toUnitH1).mono ?_
  filter_upwards [eventually_ge_atTop 1] with n hn X _
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h2 : 0 < slopeEnergy fun _ => (1:ℝ) := ramp_density.nonuniform
  have h3 := log_nonneg h1
  rw [div_self h2.ne', sub_self, abs_zero, plugError]
  positivity

end OracleCount.RegularSecond
