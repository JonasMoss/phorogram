module
public import GridCounts.JumpLLN
public import GridCounts.JumpWitness
public import GridCounts.JumpMomentBound
import Mathlib.Tactic

/-! # A positive chance of zero-price stability suffices for (J)

For oracle/notes/ratio-one-general.md §1, hypothesis (J).
Choose the number of blocks using only the desired tolerance and
success probability. The price is then fixed before the mesh limit.
The length of the blocks can still depend on the mesh.
-/

open Real Set MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

theorem StableWindow.noJump (hs : StableWindow) : NoJump := by
  obtain ⟨B,hB,hb⟩ := latticePsi_bounded
  have hr : Tendsto (fun θ : ℝ => θ^((1:ℝ)/3)) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · exact (tendsto_id.mono_left nhdsWithin_le_nhds).rpow_const_nhds_zero (by norm_num)
    filter_upwards [self_mem_nhdsWithin] with θ hθ
    exact rpow_pos_of_pos hθ _
  intro v hv
  let ε := v/2
  have hε := half_pos hv
  obtain ⟨q,hq,hstable⟩ := hs ε hε
  obtain ⟨m,⟨δ,hδ,hwin⟩,hm,hlln⟩ := (hstable.and_eventually
    ((eventually_gt_atTop (0:ℕ)).and (jump_lln_gap (mul_pos hq hε)))).exists
  have he : 0 < B+ε := add_pos hB hε
  filter_upwards [Ioo_mem_nhdsGT (lt_min one_pos (div_pos hδ he))] with h hh
  have hh1 : |h| ≤ 1 := (abs_of_pos hh.1).le.trans (lt_min_iff.mp hh.2).1.le
  have hprice := (lt_div_iff₀ he).mp (lt_min_iff.mp hh.2).2
  filter_upwards [hr.eventually hwin,hr.eventually hlln,hb,self_mem_nhdsWithin]
    with θ hwin hlln hb hθ
  let u := θ^((1:ℝ)/3)
  change 0 < θ at hθ
  have hu : 0 < u := rpow_pos_of_pos hθ _
  have heq : u^3 = θ := by
    unfold u
    rw [← rpow_mul_natCast hθ.le]
    norm_num
  obtain ⟨k,hl,hstable⟩ := hwin
  have hk : 0 < k := Nat.cast_pos.mp (pos_of_mul_pos_left
    ((Nat.cast_pos.mpr hm).trans_le hl) hu.le)
  let μ := θ^(-(4:ℝ)/15)*(latticePsi θ (-h) - latticePsi θ h)
  have hb' : μ ≤ B := by
    unfold μ
    rw [mul_sub]
    exact (sub_le_self _ (mul_nonneg (rpow_pos_of_pos hθ _).le
      (show 0 ≤ latticePsi θ h from measureReal_nonneg))).trans (hb (-h) (by rwa [abs_neg]))
  have hd := (mul_le_mul_of_nonneg_left (add_le_add_left hb' ε) hh.1.le).trans hprice.le
  have hg := hlln h hh1 k hl
  dsimp only at hg
  rw [heq] at hg
  refine (jump_witness hu (Nat.mul_pos hm hk) hh.1 hε hd hstable ?_).trans (by
    linarith)
  exact hg.trans_eq (by ring)

theorem noJump_iff_stableWindow : NoJump ↔ StableWindow :=
  ⟨NoJump.stableWindow,StableWindow.noJump⟩

end OracleCount.GridCone
