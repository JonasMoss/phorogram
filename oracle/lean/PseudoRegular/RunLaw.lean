module

public import PseudoRegular.StageG
public import PriceLaw
import Mathlib.Tactic

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular
open GeneralPilot Real

open SharpRisk


/-- The normalized excess of the universal run price has a limit at zero. -/
def RunLaw (c : ℝ) : Prop :=
  Tendsto (fun s : ℝ => s^(-(5/6):ℝ) * (priceU s - SharpRisk.sharpC)) (𝓝[>] 0) (𝓝 c)

/-- The limit is positive, since U(s) - U(0) has the order s^{5/6}. -/
theorem RunLaw.pos {c : ℝ} (h : RunLaw c) : 0 < c := by
  obtain ⟨c', K, hc, h1, -⟩ := priceU_order
  refine hc.trans_le (ge_of_tendsto h ?_)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds one_pos)]
    with s hs hs1
  have hs' : 0 < s := hs
  have h2 := mul_le_mul_of_nonneg_left (h1 s hs' hs1) (Real.rpow_nonneg hs'.le (-(5/6)))
  rwa [mul_left_comm, ← Real.rpow_add hs', neg_add_cancel, Real.rpow_zero, mul_one] at h2

end OracleCount.PseudoRegular
