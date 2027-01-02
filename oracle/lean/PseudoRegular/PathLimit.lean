module

public import PseudoRegular.PathValue
public import PseudoRegular.GridRecover
public import PseudoRegular.Rational
import PseudoRegular.Constants
import Mathlib.Tactic

/-! On any continuous path, factorial grids recover the infimum over real partitions. -/
open Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

variable {s a b H : ℝ} {w : ℝ → ℝ}

theorem path_rational_approx (hs : 0 ≤ s) (hw : Continuous w) {v : ℝ}
    (hv : pathValue s a b H w < v) :
    ∃ P ∈ rationalBins, FreePartition P ∧
      (∑ e ∈ P, pathCost a b H w e) + s*runs P < v := by
  have : Nonempty {B : Bins // FreePartition B} := ⟨⟨_,unit_free⟩⟩
  unfold pathValue at hv
  obtain ⟨⟨B,h⟩,hlt⟩ := exists_lt_of_ciInf_lt hv
  have ht : Tendsto (fun i => (∑ e ∈ B, pathCost a b H w (edge B i e)) + s*runs B)
      atTop (𝓝 ((∑ e ∈ B, pathCost a b H w e) + s*runs B)) := by
    refine Tendsto.add_const _ (tendsto_finsetSum _ fun e he => ?_)
    have hl := (shift_spec h e.1).2
    have hr := (shift_spec h e.2).2
    have hd := hr.sub hl
    have hz := sub_ne_zero.mpr (h.proper _ he).2.1.ne'
    have hW := (hw.continuousAt.tendsto.comp hr).sub (hw.continuousAt.tendsto.comp hl)
    exact (((hd.mul_const H).pow 3).const_mul (a^2) |>.div_const 12).add
      (((hW.pow 2).const_mul b).div hd hz)
  obtain ⟨i,⟨hi,hinj⟩,hnear⟩ := ((shifted_free h).and (ht.eventually_lt_const hlt)).exists
  refine ⟨_,shifted_mem B i,hi,?_⟩
  rw [Finset.sum_image hinj]
  exact lt_of_le_of_lt (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (runs_warp_le h (down i))) hs)) hnear

theorem pathGrid_tendsto (hs : 0 ≤ s) (hb : 0 ≤ b) (hH : 0 ≤ H) (hw : Continuous w) :
    Tendsto (fun n : ℕ => pathGrid s a b H (n+1).factorial w) atTop (𝓝 (pathValue s a b H w)) := by
  refine tendsto_order.2 ⟨fun v hv => Eventually.of_forall fun n =>
    hv.trans_le (pathValue_le_grid hs hb hH (Nat.factorial_pos _) w),fun v hv => ?_⟩
  obtain ⟨P,hP,hf,hv'⟩ := path_rational_approx hs hw hv
  filter_upwards [grid_recover (pathCost a b H w) hs hf hP] with n hn
  exact hn.trans_lt hv'

end OracleCount.PseudoRegular
