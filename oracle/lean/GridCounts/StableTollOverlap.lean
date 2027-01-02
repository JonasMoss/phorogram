module
public import GridCounts.StableTollLocalBend
import Mathlib.Tactic

/-! # The cost of cutting with one edge of overlap

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
The overlap subtracts a single prefix increment. This lets a crossing
test control the loss even when the increment on this edge is large.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {S : Set ℝ} {l r v γ s R : ℝ} {W : ℝ → ℝ} {F : ℝ → ℝ → ℝ}
    {x y z : ℕ → ℝ} {j m n a b c d : ℕ} {N : Finset ℝ}
variable {H : ℝ} {K i : ℕ}

/-- Overlap the two subintervals by the edge at index i. -/
def tollOverlap (S : Set ℝ) (W : ℝ → ℝ) (x : ℕ → ℝ) (a i b : ℕ) (v : ℝ) :=
  tollLocal S W x a b v - tollLocal S W x a (i+1) v - tollLocal S W x i b v

theorem Route.toll_overlap_pin (hx : Route S 0 r x j) (hs : (S ∩ Icc 0 r).Finite)
    (ha : a ≤ i) (hi : i < b) (hb : b ≤ j) (hd : i ≤ d) (hd' : d ≤ i+1)
    (W : ℝ → ℝ) (v : ℝ) :
    tollOverlap S W x a i b v ≤ pinToll S (x a) (x d) (x b) (fee W id v) := by
  have hdb : d ≤ b := hd'.trans hi
  have h₁ := hx.toll_local_mono hs le_rfl (ha.trans hd) hd' (hi.trans_le hb) W v
  have h₂ := hx.toll_local_mono hs hd hdb le_rfl hb W v
  have h₃ := pathCost_add (fee W id v) x (ha.trans hd) hdb
  unfold tollOverlap
  refine (sub_le_sub (sub_le_sub le_rfl h₁) h₂).trans_eq ?_
  unfold pinToll tollLocal
  linarith only [h₃]

theorem Route.toll_overlap_cross (hx : Route S 0 r x j) (hs : (S ∩ Icc 0 r).Finite)
    (ha : a ≤ i) (hi : i < b) (hb : b ≤ j)
    (hy : Route S (x a) (x b) y m) (oy : BestPath S (fee W id v) y m)
    (hc : c < m) (h₁ : x i < y (c+1)) (h₂ : y c < x (i+1)) :
    tollOverlap S W x a i b v ≤
      visitCrossFee (fee W id v) (x i) (x (i+1)) (y c) (y (c+1)) := by
  have hj := hi.le.trans hb
  have haj := ha.trans hj
  have hf := hs.subset (Set.inter_subset_inter_right _ (Set.Icc_subset_Icc
    (hx.site haj).2.1 (hx.site hb).2.2))
  have h₃ := hy.pinToll_edge hf oy hc
    ⟨hx.mem _ hj,hx.mono.monotoneOn haj hj ha,hx.mono.monotoneOn hj hb hi.le⟩ h₁
  have h₄ := edgeExcess_nonneg hf (hy.left ▸ hy.mem 0 (Nat.zero_le _)) (hy.site hc.le)
    ⟨hx.mem _ (hi.trans_le hb),hx.mono.monotoneOn haj (hi.trans_le hb) (Nat.le_succ_of_le ha),
      hx.mono.monotoneOn (hi.trans_le hb) hb hi⟩ h₂ (fee W id v)
  have h₅ := hy.edgeExcess_zero hf oy hc
  have h₆ := pathCost_add (fee W id v) x ha i.le_succ
  have h₇ := pathCost_add (fee W id v) x ha hi.le
  rw [pathCost_single] at h₆
  unfold edgeExcess at h₃ h₄ h₅
  unfold pinToll at h₃
  unfold visitCrossFee tollOverlap tollLocal
  linarith only [h₃,h₄,h₅,h₆,h₇]

theorem Route.toll_overlap_insert (hx : Route S 0 r x j) (hs : (S ∩ Icc 0 r).Finite)
    (ox : BestPath S (fee W id 0) x j)
    (ha : a ≤ i) (hi : i < b) (hb : b ≤ j) (hd : i ≤ d) (hd' : d ≤ i+1)
    (hy : Route S (x a) (x b) y m) (oy : BestPath S (fee W id v) y m)
    (hc : c < m) (h₁ : y c < x d) (h₂ : x d < y (c+1)) :
    tollOverlap S W x a i b v ≤ v + tollSplit W (y c) (x d) (y (c+1)) := by
  have hab : a ≤ b := ha.trans hi.le
  have hf := hs.subset (Set.inter_subset_inter_right _ (Set.Icc_subset_Icc
    (hx.site (hab.trans hb)).2.1 (hx.site hb).2.2))
  have hw : Route S (x a) (x b) (fun n => x (a+n)) (b-a) :=
    (ox.restrict hab hb).route (by simp) (by simp [Nat.add_sub_of_le hab])
  have h₃ := hw.pinToll_exchange hf ⟨d-a,by omega,by simp [Nat.add_sub_of_le (ha.trans hd)]⟩
    ⟨b-a,le_rfl,hw.right⟩ hy
    (show pathCost (fee W id v) y 0 m ≤ segmentValue S (x a) (x b) (fee W id v)+0 by
      rw [hy.optimum_cost hf oy,add_zero]) c.le_succ hc h₁ h₂
  rw [pathCost_single,tollSplit_fee W v h₁ h₂] at h₃
  linarith only [h₃,hx.toll_overlap_pin hs ha hi hb hd hd' W v]

end OracleCount.GridCone
