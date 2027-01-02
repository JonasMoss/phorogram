module
public import GridCounts.CostSlopeBase
import Mathlib.Tactic

/-! # Uniform density and linearisation errors in a window

For oracle/notes/ratio-one-general.md, §5, Step 2, (5.2). One mean
value point controls both errors. The window itself may extend outside
the support, since only points between the centre and the cell enter.
-/

open Set MeasureTheory Real
open scoped NNReal
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {f : ℝ → ℝ} {L : ℝ≥0} {D x t ρ : ℝ}

private theorem cell_secant (hd : BoundedSlope 0 1 D f)
    (hx : x ∈ Ioo (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
    ∃ z ∈ Ioo (0:ℝ) 1, |z-x| ≤ |t-x| ∧ f t-f x = deriv f z*(t-x) := by
  have ordered {u v : ℝ} (hu : 0 ≤ u) (hv : v ≤ 1) (huv : u < v) :
      ∃ z ∈ Ioo (0:ℝ) 1, z ∈ Ioo u v ∧ f v-f u = deriv f z*(v-u) := by
    obtain ⟨z,hz,he⟩ := exists_deriv_eq_slope f huv
      (hd.cont.mono (Icc_subset_Icc hu hv)) (hd.diff.mono (Ioo_subset_Ioo hu hv))
    exact ⟨z,Ioo_subset_Ioo hu hv hz,hz,((eq_div_iff (sub_pos.mpr huv).ne').mp he).symm⟩
  rcases lt_trichotomy x t with h|rfl|h
  · obtain ⟨z,hz,⟨hxz,hzt⟩,he⟩ := ordered hx.1.le ht.2 h
    refine ⟨z,hz,?_,he⟩
    rw [abs_of_pos (sub_pos.mpr hxz),abs_of_pos (sub_pos.mpr h)]
    exact sub_le_sub hzt.le le_rfl
  · exact ⟨x,hx,le_rfl,by simp⟩
  · obtain ⟨z,hz,⟨htz,hzx⟩,he⟩ := ordered ht.1 hx.2.le h
    refine ⟨z,hz,?_,by rw [← neg_sub x t,mul_neg,← he,neg_sub]⟩
    rw [abs_sub_comm z,abs_sub_comm t,abs_of_pos (sub_pos.mpr hzx),abs_of_pos (sub_pos.mpr h)]
    exact sub_le_sub_left htz.le x

/-- Pointwise errors against the constant and affine targets at the window centre. -/
theorem gauss_cell_pointwise (hd : BoundedSlope 0 1 D f)
    (hl : LipschitzOnWith L (derivWithin f (Icc 0 1)) (Icc 0 1))
    (hx : x ∈ Ioo (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) (hr : |t-x| ≤ ρ) (s : ℝ) :
    |f t-f x| ≤ D*ρ ∧ |f t-stepLine f x s t| ≤ (|s-deriv f x|+L*ρ)*ρ := by
  obtain ⟨z,hz,hzx,he⟩ := cell_secant hd hx ht
  have hρ := (abs_nonneg _).trans hr
  have h := hl.dist_le_mul z (Ioo_subset_Icc_self hz) x (Ioo_subset_Icc_self hx)
  rw [Real.dist_eq,Real.dist_eq,derivWithin_of_mem_nhds (Icc_mem_nhds hz.1 hz.2),
      derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)] at h
  have hs : |deriv f z-s| ≤ |s-deriv f x|+L*ρ := by
    rw [abs_sub_comm]
    refine (abs_sub_le _ (deriv f x) _).trans (add_le_add le_rfl ?_)
    rw [abs_sub_comm]
    exact h.trans (mul_le_mul_of_nonneg_left (hzx.trans hr) L.coe_nonneg)
  constructor
  · rw [he,abs_mul]
    exact mul_le_mul (hd.bound z hz) hr (abs_nonneg _) hd.nonneg
  · rw [stepLine,← sub_sub,he,← sub_mul,abs_mul]
    exact mul_le_mul hs hr (abs_nonneg _) (by positivity)

end OracleCount.GridCone
