module

public import RegularSecond.Aggregate.SplineTransfer

public import RegularSecond.Aggregate.SplineGap

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
open OracleCount.GeneralPilot hiding sampleLaw
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Aggregate

variable {f f' : ℝ → ℝ}

open Spline

/-- Uniform integrable control of the count-dependent error for one
fixed spline resolution, including atypical samples. -/
theorem spline_remainder (hf : UnitDensity f f') {v : ℝ → ℝ} {C c : ℝ}
    (h : Slope v (slopeEnergy f') C) (hp : Prim f v) (hc : 0 < c) :
    SplineRemainder f f' v c := by
  intro η he
  have hA : 0 < slopeEnergy f' := hf.nonuniform
  obtain ⟨Y,hy,hY⟩ := slope_remainder hf.toUnitH1 h hp hc
  obtain ⟨Z,hz,hZ⟩ := rho_remainder hf hc
  obtain ⟨K,hk,hW⟩ := wave_gap hA h hc he
  let B := 2 + 1/(2*η)
  have hb : 0 ≤ B := by unfold B; positivity
  refine ⟨_, (hy.scale (add_nonneg hb hk)).add (hz.scale (by norm_num : (0:ℝ) ≤ 2)), ?_⟩
  filter_upwards [hY,hZ,hW,drift_gap hA h.pos hc he,ords hA C hc] with n h1 h2 hw hd O
  filter_upwards [h2] with X hx m hm
  obtain ⟨R,hr,hu,hd'⟩ := h1 X
  have hs := (mul_le_mul_of_nonneg_right (show 1 ≤ R^2 by nlinarith)
    (by positivity : 0 ≤ (n:ℝ)^(-(5/6):ℝ))).trans hu
  rw [one_mul] at hs
  have h3 := hd m hm R _ hr hd'
  dsimp only at h3
  apply (exc_le h hp (J := Spline.cells c n) O.cell (O.menu m hm).1 O.Mpos X).trans
  unfold B at *
  linarith only [h3, hw m hm, hx m hm, mul_le_mul_of_nonneg_left hs hk,
    mul_le_mul_of_nonneg_left hu hb]

theorem empirical_tracks (hf : UnitDensity f f') : Tracks f f' := by
  obtain ⟨v,C,h,hp⟩ := hf.slopeData
  exact tracks_of_exc (v := v) hf fun _ hc => spline_remainder hf h hp (resolution_pos hc)

/-- Expected regret against all positive integer counts is little-o of the
hindsight scale for the empirical selector with the downward tie break. -/
theorem second_order_regret (hf : UnitDensity f f') :
    Tendsto (fun n => (∫ X, regret f pick X ∂sampleLaw f n) / unitScale f f' n)
      atTop (𝓝 0) :=
  regret_of_tracks hf (empirical_tracks hf)

/-- The full bounded empirical selector captures the leading hindsight gain. -/
theorem gain_empirical_unit (hf : UnitDensity f f') :
    Tendsto (fun n => (unitRisk f n - ∫ X, lossAt f (pick X) X ∂sampleLaw f n) /
      unitScale f f' n) atTop (𝓝 1) :=
  gain_of_tracks hf (empirical_tracks hf)

end OracleCount.RegularSecond.Aggregate
