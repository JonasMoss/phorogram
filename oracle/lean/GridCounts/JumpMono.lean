module
public import GridCounts.JumpFixed
public import GridCounts.PriceMean
public import GridCounts.PriceGapFinite
import Mathlib.Tactic

/-! # Fixed-mesh regularity of the stationary tilted intensity

For oracle/notes/ratio-one-general.md §§1 and 3, hypothesis (J).
At each sufficiently small mesh, dividing the two-boundary estimate
by the number of grid edges gives uniform convergence in the price.
The estimate depends on the mesh and does not exchange the two limits.
-/

open Real Set MeasureTheory Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

theorem lineBins_mean_uniform :
    ∀ᶠ u in 𝓝[>] (0:ℝ), TendstoUniformlyOn
      (fun (k : ℕ) β => (∫ p, (lineBins k u β p:ℝ) ∂lineLaw) / k)
      (latticePsi (u^3)) atTop (Icc (-1) 1) := by
  obtain ⟨B,_,hm⟩ := line_mean
  filter_upwards [hm] with u h
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  have hsmall := (tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop
    (B * (1/u)^((1:ℝ)/5))
  filter_upwards [hsmall.eventually (gt_mem_nhds hε),eventually_gt_atTop (0:ℕ)]
    with k hbound hk β hβ
  have hk' : (0:ℝ) < k := Nat.cast_pos.mpr hk
  rw [dist_comm, Real.dist_eq, div_sub' hk'.ne',abs_div,abs_of_pos hk']
  exact (div_le_div_of_nonneg_right (h β (abs_le.mpr hβ) k hk) hk'.le).trans_lt hbound

theorem latticePsi_regular :
    ∀ᶠ θ in 𝓝[>] (0:ℝ), AntitoneOn (latticePsi θ) (Icc (-1) 1) ∧
      ContinuousOn (latticePsi θ) (Icc (-1) 1) := by
  have hroot : Tendsto (fun θ:ℝ => θ ^ ((1:ℝ)/3)) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · exact (tendsto_id.rpow_const_nhds_zero (by norm_num : (0:ℝ)<1/3)).mono_left
        nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin] with θ hθ
    exact Real.rpow_pos_of_pos hθ _
  filter_upwards [self_mem_nhdsWithin,hroot.eventually lineBins_mean_uniform] with θ hθ hu
  have hθ' : 0 < θ := hθ
  have hpos := Real.rpow_pos_of_pos hθ' ((1:ℝ)/3)
  have hid : (θ^((1:ℝ)/3))^3 = θ := by rw [← Real.rpow_mul_natCast hθ'.le]; norm_num
  rw [hid] at hu
  constructor
  · intro x hx y hy hxy
    refine le_of_tendsto_of_tendsto (hu.tendsto_at hy) (hu.tendsto_at hx) ?_
    filter_upwards [eventually_gt_atTop (0:ℕ)] with k hk
    exact div_le_div_of_nonneg_right (lineBins_mean_antitone hk hpos hxy) (Nat.cast_nonneg _)
  · apply hu.continuousOn
    apply Eventually.frequently
    filter_upwards [eventually_gt_atTop (0:ℕ)] with k hk
    exact ((lineBins_mean_continuous hk hpos).div_const (k:ℝ)).continuousOn

/-- With the mesh fixed, the rescaled difference vanishes as the two
prices approach zero. In (J) the mesh tends to zero first. -/
theorem latticePsi_fixed_limit :
    ∀ᶠ θ in 𝓝[>] (0:ℝ), Tendsto
      (fun h => θ^(-(4:ℝ)/15) * (latticePsi θ (-h) - latticePsi θ h)) (𝓝 0) (𝓝 0) := by
  filter_upwards [latticePsi_regular] with θ hθ
  have hc := hθ.2.continuousAt (Icc_mem_nhds (by norm_num : (-1:ℝ) < 0) zero_lt_one)
  have hn : Tendsto (fun h : ℝ => -h) (𝓝 0) (𝓝 0) := by
    have ht : Tendsto (fun h : ℝ => h) (𝓝 0) (𝓝 0) := tendsto_id
    simpa only [neg_zero] using ht.neg
  simpa only [Function.comp_def, sub_self, mul_zero] using
    ((hc.tendsto.comp hn).sub hc.tendsto).const_mul (θ^(-(4:ℝ)/15))

end OracleCount.GridCone
