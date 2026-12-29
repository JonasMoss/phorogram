module
public import GridCounts.JumpMono
public import GridCounts.JumpMomentBound
import Mathlib.Tactic

/-! # The successive limits in (J)

For oracle/notes/ratio-one-general.md §1. Boundedness of the rescaled
intensity ensures the real limsup is finite. Price monotonicity makes
the gap nonnegative for positive h.
-/

open Real Set MeasureTheory Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

theorem latticePsi_gap_bounds :
    ∀ᶠ h in 𝓝[>] (0:ℝ),
      (∀ᶠ θ in 𝓝[>] (0:ℝ), 0 ≤ θ^(-(4:ℝ)/15) * (latticePsi θ (-h) - latticePsi θ h)) ∧
      IsBoundedUnder (· ≤ ·) (𝓝[>] (0:ℝ))
        (fun θ => θ^(-(4:ℝ)/15) * (latticePsi θ (-h) - latticePsi θ h)) := by
  obtain ⟨C,_,hc⟩ := latticePsi_bounded
  filter_upwards [Ioo_mem_nhdsGT one_pos] with h hh
  constructor
  · filter_upwards [self_mem_nhdsWithin,latticePsi_regular] with θ hθ hr
    have hn := hr.1 (show -h ∈ Icc (-1) 1 by constructor <;> linarith [hh.1,hh.2])
      (show h ∈ Icc (-1) 1 by constructor <;> linarith [hh.1,hh.2]) (neg_le_self hh.1.le)
    exact mul_nonneg (rpow_pos_of_pos hθ _).le (sub_nonneg.mpr hn)
  · apply isBoundedUnder_of_eventually_le (a := C)
    filter_upwards [self_mem_nhdsWithin,hc] with θ hθ ht
    rw [mul_sub]
    have hn : 0 ≤ latticePsi θ h := measureReal_nonneg
    exact (sub_le_self _ (mul_nonneg (rpow_pos_of_pos hθ _).le hn)).trans
      (ht (-h) (by rw [abs_neg,abs_of_pos hh.1]; exact hh.2.le))

theorem noJump_iff_limsup :
    NoJump ↔ Tendsto (fun h => limsup
      (fun θ => θ^(-(4:ℝ)/15) * (latticePsi θ (-h) - latticePsi θ h)) (𝓝[>] 0))
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
  constructor
  · intro hj
    refine tendsto_order.mpr ⟨fun a ha => ?_,fun b hb => ?_⟩
    · filter_upwards [latticePsi_gap_bounds] with h hbounds
      refine ha.trans_le (le_limsup_of_le hbounds.2 fun a ha => ?_)
      obtain ⟨_,hx,hy⟩ := (hbounds.1.and ha).exists
      exact hx.trans hy
    · filter_upwards [latticePsi_gap_bounds,hj (b/2) (half_pos hb)] with h hbounds hgap
      exact (limsup_le_of_le (isCoboundedUnder_le_of_eventually_le _ hbounds.1) hgap).trans_lt
        (half_lt_self hb)
  · intro hj ε hε
    filter_upwards [latticePsi_gap_bounds,hj.eventually (gt_mem_nhds hε)] with h hbounds hlim
    exact (eventually_lt_of_limsup_lt hlim hbounds.2).mono fun _ ht => ht.le

end OracleCount.GridCone
