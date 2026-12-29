module
public import GridCounts.JumpMono
import Mathlib.Tactic

/-! # Compact rectangles of mesh and price

For oracle/notes/ratio-one-general.md §1, (J). A positive lower bound
on θ makes the finite-mean approximation uniform over both variables.
This gives joint continuity away from θ = 0.
-/

open Real Set MeasureTheory Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

theorem latticePsi_joint :
    ∃ r > (0:ℝ), ∀ d > (0:ℝ), ContinuousOn (fun t : ℝ × ℝ => latticePsi t.1 t.2)
      (Icc d r ×ˢ Icc (-1) 1) := by
  obtain ⟨B,hB,hm⟩ := line_mean
  have hroot : Tendsto (fun θ:ℝ => θ ^ ((1:ℝ)/3)) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · exact (tendsto_id.rpow_const_nhds_zero (by norm_num : (0:ℝ)<1/3)).mono_left
        nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin] with θ hθ
    exact rpow_pos_of_pos hθ _
  obtain ⟨r,hr,hsmall⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp (hroot.eventually hm)
  refine ⟨r,hr,fun d hd => ?_⟩
  let F := fun (k : ℕ) (t : ℝ × ℝ) =>
    (∫ p, (lineBins k (t.1^((1:ℝ)/3)) t.2 p:ℝ) ∂lineLaw) / k
  have hlim : TendstoUniformlyOn F (fun t => latticePsi t.1 t.2) atTop
      (Icc d r ×ˢ Icc (-1) 1) := by
    refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
    have hsmall' := (tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop
      (B * (1/d^((1:ℝ)/3))^((1:ℝ)/5))
    filter_upwards [hsmall'.eventually (gt_mem_nhds hε),eventually_gt_atTop (0:ℕ)]
      with k hbound hk t ht
    have hk' : (0:ℝ) < k := Nat.cast_pos.mpr hk
    have ht' : 0 < t.1 := hd.trans_le ht.1.1
    have h := hsmall (show t.1 ∈ Ioc 0 r from ⟨ht',ht.1.2⟩)
      t.2 (abs_le.mpr ht.2) k hk
    have hid : (t.1^((1:ℝ)/3))^3 = t.1 := by rw [← rpow_mul_natCast ht'.le]; norm_num
    rw [hid] at h
    unfold F
    rw [dist_comm,Real.dist_eq,div_sub' hk'.ne',abs_div,abs_of_pos hk']
    refine lt_of_le_of_lt (div_le_div_of_nonneg_right (h.trans ?_) hk'.le) hbound
    apply mul_le_mul_of_nonneg_left _ hB.le
    apply rpow_le_rpow (by positivity) _ (by norm_num)
    exact one_div_le_one_div_of_le (by positivity) (rpow_le_rpow hd.le ht.1.1 (by norm_num))
  apply hlim.continuousOn
  apply Eventually.frequently
  filter_upwards [eventually_gt_atTop (0:ℕ)] with k hk t ht
  have hu : 0 < t.1^((1:ℝ)/3) := rpow_pos_of_pos (hd.trans_le ht.1.1) _
  have hc : Continuous (fun s : ℝ × ℝ => (s.1^((1:ℝ)/3),s.2)) := by fun_prop (disch := norm_num)
  exact (((lineBins_mean_joint hk hu t.2).comp (x := t)
    (f := fun s : ℝ × ℝ => (s.1^((1:ℝ)/3),s.2)) hc.continuousAt).div_const
    (k:ℝ)).continuousWithinAt

end OracleCount.GridCone
