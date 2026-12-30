module
public import GridCounts.StableVisitOrdered
public import GridCounts.StableVisitMixed
public import GridCounts.StableVisitShared
public import GridCounts.StableVisitLoadPack
import Mathlib.Tactic

/-! # The loss from keeping only blocks of ordered runs

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
In every block that fails the run requirement the two counts agree,
except in a set of blocks indexed by lost runs. Bound the total load
of those blocks by packing clipped durations.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


theorem Route.visit_ordered_error {S : Set ℝ} {L b h d t Q : ℝ} {x y : ℕ → ℝ}
    {j m M P r : ℕ} {W : ℝ → ℝ} (hx : Route S 0 L x j) (hy : Route S 0 L y m)
    (hb : 0 < b) (hd : 0 < d) (hM : 0 < M) (hr : r < P)
    (hQ : P*b*t^2 ≤ Q) (I : Finset ℕ) :
    visitOrderedError b P r W h M x j y m I ≤
      (j - bridgeClip t d x j) + (m - bridgeClip t d y m) +
        8*(1+Q/d)*(((visitLoss W h M x j y m).card:ℝ)+(visitLoss W h M y m x j).card) := by
  obtain ⟨U,hU,hu⟩ := visit_clean_cover (W:=W) (h:=h) hx hy hb hM P r
  obtain ⟨V,hV,hv⟩ := visit_clean_cover (W:=W) (h:=h) hy hx hb hM P r
  have hP := Nat.zero_lt_of_lt hr
  let X := visitLoad b P r x j
  let Y := visitLoad b P r y m
  let J := I.filter (fun i => ¬visitOrdered b P r W h M x j y m i)
  have hsum : ∑ i ∈ J, |Y i-X i| ≤ ∑ i ∈ U ∪ V, (X i+Y i) := by
    have hs : ∑ i ∈ J, |Y i-X i| = ∑ i ∈ J ∩ (U ∪ V), |Y i-X i| := by
      symm
      refine sum_subset inter_subset_left fun i hi hi' => ?_
      have hn : i ∉ U ∧ i ∉ V := not_or.mp (mt mem_union.mpr (fun h => hi' (mem_inter.mpr ⟨hi,h⟩)))
      have he : X i = Y i := (visit_clean_or_eq hx hy (hu i hn.1) (hv i hn.2)).resolve_left
        (mem_filter.mp hi).2
      rw [he,sub_self,abs_zero]
    rw [hs]
    refine (sum_le_sum ?_).trans (sum_le_sum_of_subset_of_nonneg inter_subset_right ?_)
    · intro i _
      have h₁ : 0 ≤ X i := Nat.cast_nonneg _
      have h₂ : 0 ≤ Y i := Nat.cast_nonneg _
      rw [abs_le]
      constructor <;> linarith only [h₁,h₂]
    · exact fun _ _ _ => add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  rw [sum_add_distrib] at hsum
  have hcard := Nat.cast_le (α:=ℝ) |>.mpr
    ((card_union_le U V).trans (Nat.add_le_add hU hV))
  push_cast at hcard
  refine (hsum.trans (add_le_add (hx.visit_load_pack hb hd hP hr t (U ∪ V))
    (hy.visit_load_pack hb hd hP hr t (U ∪ V)))).trans ?_
  have h₁ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hQ hd.le)
    (Nat.cast_nonneg (α:=ℝ) (U ∪ V).card)
  have h₂ := mul_le_mul_of_nonneg_left hcard
    (show 0 ≤ 1+Q/d by have := (show 0 ≤ P*b*t^2 by positivity).trans hQ; positivity)
  linarith only [h₁,h₂]

end OracleCount.GridCone
