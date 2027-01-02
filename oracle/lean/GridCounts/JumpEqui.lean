module
public import GridCounts.JumpEquiCompact
public import GridCounts.JumpEquiLimsup
import Mathlib.Tactic

/-! # Equicontinuity at zero price and (J)

For oracle/notes/ratio-one-general.md §1. Monotonicity makes the
bound for one pair of prices valid throughout the interval between
them. Joint continuity on compact rectangles lets us choose the
upper mesh cutoff independently of the tolerance.
-/

open Real Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

private theorem scaled_gap_controls {h θ β : ℝ} (hh : h ∈ Ioo (0:ℝ) 1)
    (hθ : 0 < θ) (hβ : |β| ≤ h) (ha : AntitoneOn (latticePsi θ) (Icc (-1) 1)) :
    dist (θ^(-(4:ℝ)/15) * latticePsi θ 0) (θ^(-(4:ℝ)/15) * latticePsi θ β) ≤
      θ^(-(4:ℝ)/15) * (latticePsi θ (-h) - latticePsi θ h) := by
  have hy : h ∈ Icc (-1:ℝ) 1 := abs_le.mp ((abs_of_pos hh.1).le.trans hh.2.le)
  have hx : -h ∈ Icc (-1:ℝ) 1 := abs_le.mp (by rw [abs_neg]; exact abs_le.mpr hy)
  have hz : (0:ℝ) ∈ Icc (-1:ℝ) 1 := by constructor <;> norm_num
  have hb := abs_le.mp (hβ.trans hh.2.le)
  obtain ⟨hl,hr⟩ := abs_le.mp hβ
  rw [Real.dist_eq,← mul_sub,abs_mul,abs_of_pos (rpow_pos_of_pos hθ _)]
  refine mul_le_mul_of_nonneg_left (abs_le.mpr ⟨?_,?_⟩) (by positivity)
  · rw [neg_sub]
    exact sub_le_sub (ha hz hy hh.1.le) (ha hx hb hl)
  · exact sub_le_sub (ha hx hz (neg_nonpos.mpr hh.1.le)) (ha hb hy hr)

theorem noJump_iff_equicontinuousAt :
    NoJump ↔ ∃ r > (0:ℝ), EquicontinuousAt
      (fun (θ : Ioc (0:ℝ) r) β => (θ:ℝ)^(-(4:ℝ)/15) * latticePsi θ β) 0 := by
  constructor
  · intro hj
    obtain ⟨r,hr,hc⟩ := latticePsi_joint
    refine ⟨r,hr,Metric.equicontinuousAt_iff.mpr fun ε hε => ?_⟩
    obtain ⟨h,hh,hj'⟩ := ((show ∀ᶠ h in 𝓝[>] (0:ℝ), h ∈ Ioo 0 1 from
      Ioo_mem_nhdsGT one_pos).and (hj (ε/2) (half_pos hε))).exists
    obtain ⟨d,hd,hsmall⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
      (latticePsi_regular.and hj')
    have hcont : ContinuousOn (fun t : ℝ × ℝ => t.1^(-(4:ℝ)/15) * latticePsi t.1 t.2)
        (Icc d r ×ˢ Icc (-1) 1) := by
      refine (continuous_fst.continuousOn.rpow_const ?_).mul (hc d hd)
      exact fun _ ht => .inl (lt_of_lt_of_le hd ht.1.1).ne'
    obtain ⟨δ,hδ,huniform⟩ := Metric.uniformContinuousOn_iff.mp
      ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hcont) ε hε
    refine ⟨min h δ,lt_min hh.1 hδ,fun β hβ θ => ?_⟩
    rw [Real.dist_eq,sub_zero,lt_min_iff] at hβ
    rcases le_total (θ:ℝ) d with hle|hle
    · have ht := hsmall (show (θ:ℝ) ∈ Ioc 0 d from ⟨θ.2.1,hle⟩)
      exact (scaled_gap_controls hh θ.2.1 hβ.1.le ht.1.1).trans_lt
        (ht.2.trans_lt (half_lt_self hε))
    · have hm : (θ:ℝ) ∈ Icc d r := ⟨hle,θ.2.2⟩
      refine huniform (θ,0) ⟨hm,by constructor <;> norm_num⟩
        (θ,β) ⟨hm,abs_le.mp (hβ.1.le.trans hh.2.le)⟩ ?_
      simpa only [Prod.dist_eq,dist_self,dist_zero_right,dist_zero_left,Real.norm_eq_abs,
        max_lt_iff] using And.intro hδ hβ.2
  · rintro ⟨r,hr,he⟩ ε hε
    obtain ⟨δ,hδ,h⟩ := Metric.equicontinuousAt_iff.mp he (ε/2) (half_pos hε)
    filter_upwards [Ioo_mem_nhdsGT hδ] with b hb
    filter_upwards [Ioo_mem_nhdsGT hr] with θ hθ
    have hz : θ ∈ Ioc (0:ℝ) r := ⟨hθ.1,hθ.2.le⟩
    have h₁ := h (-b) (by rw [Real.dist_eq,sub_zero,abs_neg,abs_of_pos hb.1]; exact hb.2) ⟨θ,hz⟩
    have h₂ := h b (by rw [Real.dist_eq,sub_zero,abs_of_pos hb.1]; exact hb.2) ⟨θ,hz⟩
    rw [dist_comm,Real.dist_eq] at h₁
    rw [Real.dist_eq] at h₂
    rw [mul_sub]
    linarith only [(abs_lt.mp h₁).2,(abs_lt.mp h₂).2]

end OracleCount.GridCone
