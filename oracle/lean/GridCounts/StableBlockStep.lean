module
public import GridCounts.StableBlockShift
public import GridCounts.StableBlockEvent
import Mathlib.Tactic

/-! # From one block level to the next

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
A move either forces selection or preserves the optimal path. In
the latter case the chosen site witnesses a block with one fewer
contact and still lies in the wider strip.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


namespace BlockSpec

variable {P : BlockSpec} {k i j r : ℕ} {z h d : ℝ} {W V : ℝ → ℝ} {x : ℕ → ℝ}

theorem witness.near {p : Path × Path}
    (hw : P.witness k r P.H z (linePath p))
    (hf : uniqueFirst (latticeSites 0 P.u) (fee (linePath p) id 0)) :
    stripNearSite (latticeSites 0 P.u) 0 (P.u*k) z P.H (linePath p) := by
  obtain ⟨x,j,hx,hb,hz⟩ := hw
  obtain ⟨i,hi,hzi⟩ := mem_biUnion.mp hz
  obtain ⟨v,_,hv,hs,hl,hr,hc⟩ := points_mem hzi
  exact stripNearSite_of_optimal hf hx hb (hv.trans_le (mem_filter.mp hi).2.1) hs hl hr hc

theorem witness.step (hw : P.witness k (r+1) P.H z W)
    (hV : ∀ a ∈ latticeSites 0 P.u ∩ Icc 0 (P.u*k), V a = raiseSite z d W a)
    (hd : 2*P.H < d) (hd' : P.H+d ≤ P.wide) :
    splitUsed (latticeSites 0 P.u) 0 (P.u*k) z V ∨ P.witness k r P.wide z V := by
  obtain ⟨x,j,hx,hb,hz⟩ := hw
  obtain ⟨i,hi,hzi⟩ := mem_biUnion.mp hz
  obtain ⟨hi,hj,hcap,hready,hlater,hwide,hlevel⟩ := mem_filter.mp hi
  obtain ⟨v,_,hv,_,hl,hr,_⟩ := points_mem hzi
  apply or_iff_not_imp_left.mpr
  intro hu
  unfold splitUsed at hu
  push Not at hu
  obtain ⟨y,m,hy,ho,hn⟩ := hu
  have hb' : BestPath (latticeSites 0 P.u) (fee V id 0) x j := by
    refine BestPath.transfer_skip ?_ hx hb (hx.skips_site (hv.trans_le hj) hl hr) hy ho hn
    intro a ha hne
    simp [hV a ha,raiseSite,hne]
  obtain ⟨he,he',hz',hs⟩ := shift_points hx hV hj hzi hd hd'
  refine ⟨x,j,hx,hb',mem_biUnion.mpr ⟨i,mem_filter.mpr
    ⟨hi,hj,hcap,hready,?_,by rwa [he'],by rw [he,card_erase_of_mem hzi,hlevel,Nat.add_sub_cancel]⟩,
    hz'⟩⟩
  intro a ha hJ hclear
  have hg : i+P.d ≤ i+a*P.d := Nat.add_le_add_left (Nat.le_mul_of_pos_left _ ha) _
  exact hlater a ha hJ ⟨hclear.1,hclear.2.1,(hs _ hg hclear.1).symm.trans hclear.2.2⟩

end BlockSpec
end OracleCount.GridCone
