module

public import RegularSecond.Aggregate.AuxSharp

public import RegularSecond.Aggregate.Transfer

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
open OracleCount.GeneralPilot hiding sampleLaw
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Aggregate

variable {f f' : ℝ → ℝ}

open Spline

/-- The common shift in the spline criterion cancels. Only the part varying
with the count needs an integrable bound, uniform over the menu. -/
def SplineRemainder (f f' v : ℝ → ℝ) (c : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ Y, Remainder f Y ∧ ∀ᶠ n : ℕ in atTop,
    ∀ᵐ X ∂sampleLaw f n, ∀ m ∈ menu n,
      |exc f f' v (Spline.cells c n) m X| ≤ η * gap f' n m + Y ⟨n,X⟩

theorem tracks_of_exc (hf : UnitDensity f f') {v : ℝ → ℝ}
    (hs : ∀ c ∈ resolutions, SplineRemainder f f' v c) : Tracks f f' := by
  apply tracks_of_splines hf
  intro η he c hc
  obtain ⟨Y,hy,hY⟩ := hs c hc η he
  refine ⟨_,hy.scale (by norm_num : (0:ℝ) ≤ 2),?_⟩
  filter_upwards [hY,menu_pos] with n hn hp
  filter_upwards [hn,hf.toUnitH1.ae_mem n] with X hX hx
  have hw : 0 ≤ globalWeight n X c := by unfold globalWeight; dsimp; positivity
  refine ⟨_, hw, le_rfl, fun m k hm hk => ?_⟩
  dsimp only [marginLoss, cells]
  unfold Spline.cells at hX
  rw [crit_split hf.toUnitH1 v (hp m hm) hx, crit_split hf.toUnitH1 v (hp k hk) hx]
  linarith only [mul_le_mul_of_nonneg_left (abs_le.mp (hX m hm)).1 hw,
    mul_le_mul_of_nonneg_left (abs_le.mp (hX k hk)).2 hw,
    mul_nonneg (wpos ⟨n,X⟩).le (hy.1 ⟨n,X⟩)]

theorem gain_of_spline_remainder (hf : UnitDensity f f') {v : ℝ → ℝ}
    (hs : ∀ c ∈ resolutions, SplineRemainder f f' v c) :
    Tendsto (fun n => (unitRisk f n - ∫ X, lossAt f (pick X) X ∂sampleLaw f n) /
      unitScale f f' n) atTop (𝓝 1) :=
  gain_of_tracks hf (tracks_of_exc hf hs)

end OracleCount.RegularSecond.Aggregate
