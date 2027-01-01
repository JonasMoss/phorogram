import PoleRisk.Tame
import TameRisk.Shape.Power

/-! # Equal bins for the density (1-β) x^(-β)

`pow_equal`: for 0 < β < 1/2 the least mean loss of k equal bins, over all k ≥ 1, is of order n^(-(1-2β)/(2(1-β))). No
o-minimal structure is used. `pow_steepest`: this density satisfies the condition of `tame_equal` on the poles. -/

open MeasureTheory Set Filter Asymptotics
open scoped Topology
noncomputable section
namespace OracleCount.PoleRisk
open TameRisk Shape FrequencyRule FixedPlaces

variable {β : ℝ}

theorem pow_mono (hβ : 0 < β) (hβ1 : β < 1) : MonoPieces (pow β) := by
  refine ⟨∅, fun l r hl _ hr _ => Or.inr fun x hx y hy hxy => ?_⟩
  have hx0 := hl.trans_lt hx.1
  have h1 : 0 < 1-β := by linarith
  rw [pow_eq ⟨hx0, hx.2.le.trans hr⟩, pow_eq ⟨hl.trans_lt hy.1, hy.2.le.trans hr⟩]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hx0 hxy (by linarith)) h1.le

theorem pow_pole (hβ1 : β < 1) : HasPole (pow β) β := by
  refine Or.inl ⟨0, ⟨le_rfl, one_pos⟩, 1-β, by linarith, IsEquivalent.refl.congr_left ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with x hx
  rw [pow_eq ⟨hx.1, hx.2.le⟩, sub_zero, abs_of_pos hx.1]

theorem pow_steep (hβ : 0 < β) (hβ1 : β < 1) : NoSteeper (pow β) β := by
  have h1 : 0 < 1-β := by linarith
  intro p hp
  rcases hp.1.eq_or_lt with rfl | hp0
  · refine (isBigOWith_of_le' (c := 1-β) _ fun x => ?_).isBigO.congr' (f₁ := fun x => (1-β)*|x-0|^(-β)) ?_ .rfl
    · rw [norm_mul, Real.norm_of_nonneg h1.le]
    · filter_upwards [self_mem_nhdsWithin] with x hx
      rw [pow_eq ⟨hx.1.1, hx.1.2.le⟩, sub_zero, abs_of_pos hx.1.1]
  · refine IsBigO.of_bound ((1-β)*(p/2)^(-β)) ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (half_lt_self hp0))] with x hx hx2
    have hxp : 0 < |x-p| := abs_pos.mpr (sub_ne_zero.mpr hx.2)
    have hxp1 : |x-p| ≤ 1 := abs_le.mpr ⟨by linarith [hx.1.1, hp.2], by linarith [hx.1.2]⟩
    have h3 : 1 ≤ |x-p|^(-β) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hxp hxp1 (by linarith)
    have h4 : x^(-β) ≤ (p/2)^(-β) := Real.rpow_le_rpow_of_nonpos (by positivity) (le_of_lt hx2) (by linarith)
    have h5 : 0 < x^(-β) := Real.rpow_pos_of_pos hx.1.1 _
    rw [pow_eq ⟨hx.1.1, hx.1.2.le⟩, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    calc (1-β)*x^(-β) ≤ (1-β)*(p/2)^(-β) * 1 := by rw [mul_one]; gcongr
      _ ≤ _ := by gcongr

/-- **Equal bins at a pole.** For (1-β) x^(-β) with 0 < β < 1/2. -/
theorem pow_equal (hβ : 0 < β) (hβ1 : β < 1/2) : OfOrder (equalRisk (pow β)) (equalRate β) :=
  equal_rate (pow_dens hβ1) (pow_mono hβ (by linarith)) hβ hβ1 (pow_steep hβ (by linarith))
    (pow_pole (by linarith))

/-- **The condition of the theorem for tame densities holds.** For rational β the density is definable in the field of
real numbers. -/
theorem pow_steepest (hβ : 0 < β) (hβ1 : β < 1) : Steepest (pow β) β := by
  have hb : ∀ p, 0 < p → ∀ᶠ x in 𝓝 p, pow β x ≤ (1-β)*(p/2)^(-β) := fun p hp => by
    filter_upwards [Ioi_mem_nhds (half_lt_self hp)] with x hx
    have h1 : 0 < 1-β := by linarith
    have hx0 : p/2 < x := hx
    by_cases hx1 : x ∈ Ioc (0:ℝ) 1
    · rw [pow_eq hx1]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by positivity) hx0.le (by linarith)) h1.le
    · rw [pow, indicator_of_notMem hx1]; positivity
  have hn : ∀ p, 0 < p → ∀ F : Filter ℝ, F.NeBot → F ≤ 𝓝 p → ¬ Tendsto (pow β) F atTop := fun p hp F _ hF hT => by
    obtain ⟨x, h1, h2⟩ := ((Filter.Eventually.filter_mono hF (hb p hp)).and (hT.eventually_gt_atTop ((1-β)*(p/2)^(-β)))).exists
    exact absurd h1 (not_le.mpr h2)
  refine ⟨fun p hp hT => ?_, fun p hp hT => absurd hT (hn p hp.1 _ inferInstance nhdsWithin_le_nhds), pow_pole hβ1⟩
  rcases hp.1.eq_or_lt with rfl | hp0
  · refine Or.inl ⟨1-β, by linarith, IsEquivalent.refl.congr_left ?_⟩
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with x hx
    rw [pow_eq ⟨hx.1, hx.2.le⟩, sub_zero, abs_of_pos hx.1]
  · exact absurd hT (hn p hp0 _ inferInstance nhdsWithin_le_nhds)

end OracleCount.PoleRisk
