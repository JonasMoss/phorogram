module
public import GridCounts.StableBlockPack
public import GridCounts.StableBlock
import Mathlib.Tactic

/-! # Counting blocks by their contacts

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
A site belongs to only one open bin and therefore at most d blocks.
An empty first block followed by J unsuccessful trials gives a
separated start. For reverse shifts use the wider strip's count cap.
-/

open Finset
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
namespace BlockSpec

theorem level_le {P : BlockSpec} {l r : ℝ} {x : ℕ → ℝ} {j : ℕ}
    (hx : Route (latticeSites 0 P.u) l r x j) (W : ℝ → ℝ) (s : ℕ) :
    (P.level W x j (s+1)).card ≤ P.d * (P.sites W x j (s+1) P.H).card := by
  let f (v : ℕ) := stripPoints P.hu P.H W (x v) (x (v+1))
  refine block_overlap_le (j := j) _ f (fun i hi => (mem_filter.mp hi).2.1) ?_ ?_
  · intro a ha b hb hab
    refine disjoint_left.mpr fun z hz hz' => ?_
    obtain ⟨_,hl,hr⟩ := stripGrid_mem P.hu (mem_filter.mp hz).1
    obtain ⟨_,hl',hr'⟩ := stripGrid_mem P.hu (mem_filter.mp hz').1
    exact hab (hx.refine_unique ha hb (p := z) (by linarith [P.hu]) (by linarith [P.hu])
      (by linarith [P.hu]) (by linarith [P.hu]))
  intro i hi
  obtain ⟨_,_,_,_,_,_,hc⟩ := mem_filter.mp hi
  exact card_pos.mp (hc.symm ▸ Nat.succ_pos s : 0 < (P.points P.H W x i).card)

theorem level_zero_le {P : BlockSpec} (hd : 0 < P.d) (hJ : 0 < P.J) (hc : 0 ≤ P.cap)
    (W : ℝ → ℝ) (x : ℕ → ℝ) (j : ℕ) :
    ((P.level W x j 0).card:ℝ) ≤ P.cap/P.J + P.d := by
  let I := P.level W x j 0
  rcases I.eq_empty_or_nonempty with h | ⟨i,hi⟩
  · change (I.card:ℝ) ≤ _
    rw [h,card_empty,Nat.cast_zero]
    positivity
  have hj : (j:ℝ) ≤ P.cap := (mem_filter.mp hi).2.2.1
  have hsep (a) (ha : a ∈ I) (v) (hv : 0 < v) (hJ' : v ≤ P.J) : a+v*P.d ∉ I := by
    intro hb
    obtain ⟨_,hm,_,hr,_,_,hz⟩ := mem_filter.mp hb
    exact (mem_filter.mp ha).2.2.2.2.1 v hv hJ' ⟨hm,hr,card_eq_zero.mp hz⟩
  have hpack := Nat.cast_le (α := ℝ) |>.mpr
    (block_stride_le (j := j) hd I (fun a ha => mem_range.mp (mem_filter.mp ha).1) hsep)
  push_cast at hpack
  change (I.card:ℝ) ≤ _
  rw [← sub_le_iff_le_add,le_div_iff₀ (Nat.cast_pos.mpr hJ)]
  linarith only [hpack,hj]

theorem wide_le (P : BlockSpec) (W : ℝ → ℝ) (x : ℕ → ℝ) (j s : ℕ) :
    (P.sites W x j s P.wide).card ≤ (P.level W x j s).card * ((3*P.n+1)*P.B) := by
  refine card_biUnion_le.trans ((sum_le_sum (fun i (hi : i ∈ P.level W x j s) =>
    (mem_filter.mp hi).2.2.2.2.2.1)).trans ?_)
  rw [sum_const,smul_eq_mul]

end BlockSpec
end OracleCount.GridCone
