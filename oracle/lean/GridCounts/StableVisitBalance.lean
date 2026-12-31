module
public import GridCounts.StableVisitTail
public import GridCounts.StableVisitNested
import Mathlib.Tactic

/-! # The count gap on the retained blocks

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Use one shift for the two paths. A small absolute error after dropping
blocks controls the count gap even when the two signs cancel.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


def visitRemainder (b : ℝ) (N r : ℕ) (s A c : ℝ)
    (x : ℕ → ℝ) (j : ℕ) (y : ℕ → ℝ) (m : ℕ) :=
  let I := visitBlocks b N r x j ∪ visitBlocks b N r y m
  let X := visitLoad b N r x j
  let Y := visitLoad b N r y m
  ∑ i ∈ I \ visitRetained I X Y s A c, |Y i-X i|

def visitBalance (b : ℝ) (N r : ℕ) (s A c : ℝ)
    (x : ℕ → ℝ) (j : ℕ) (y : ℕ → ℝ) (m : ℕ) :=
  let I := visitBlocks b N r x j ∪ visitBlocks b N r y m
  let X := visitLoad b N r x j
  let Y := visitLoad b N r y m
  ∑ i ∈ visitRetained I X Y s A c, (Y i-X i)

variable {S : Set ℝ} {x y : ℕ → ℝ} {j m N : ℕ} {L b A e t J K : ℝ}

theorem visitBalance_error (b : ℝ) (N r : ℕ) (s A c : ℝ)
    (x : ℕ → ℝ) (j : ℕ) (y : ℕ → ℝ) (m : ℕ) :
    |(m:ℝ)-j-visitBalance b N r s A c x j y m| ≤ visitRemainder b N r s A c x j y m := by
  let I := visitBlocks b N r x j ∪ visitBlocks b N r y m
  let X := visitLoad b N r x j
  let Y := visitLoad b N r y m
  have h : ∑ i ∈ I, (Y i-X i) = (m:ℝ)-j := by
    rw [sum_sub_distrib,visitLoad_total (show visitBlocks b N r y m ⊆ I from subset_union_right),
      visitLoad_total (show visitBlocks b N r x j ⊆ I from subset_union_left)]
  have hs : visitRetained I X Y s A c ⊆ I := union_subset (filter_subset _ _) (filter_subset _ _)
  rw [← h,← sum_sdiff hs]
  unfold visitBalance
  dsimp only
  rw [add_sub_cancel_right]
  exact abs_sum_le_sum_abs _ _

theorem visitDomination.remainder_at (h : visitDomination x j y m b A (e*t))
    (h' : visitDomination y m x j b A (e*t)) (hx : Route S 0 L x j) (hy : Route S 0 L y m)
    (hb : 0 < b) (hA : 0 < A) (he : 0 < e) (ht : 0 < t) (hJ : 0 < J) (hK : 0 < K)
    (hj : (j:ℝ) ≤ J*t) (hm : (m:ℝ) ≤ J*t) (ha : A ≤ e*t)
    (hN : 0 < N) {r : ℕ} (hr : r < N)
    (hbd' : ((visitBoundary b N r x j).card:ℝ) + (visitBoundary b N r y m).card ≤ e*t)
    (hX : ∀ r < N, ((visitBlocks b N r x j).card:ℝ) ≤ K/√(N*b))
    (hY : ∀ r < N, ((visitBlocks b N r y m).card:ℝ) ≤ K/√(N*b)) :
    visitRemainder b N r (e/(2*A*K)*t*√(N*b)) A (e/J) x j y m ≤ 22*e*t := by
  let I := visitBlocks b N r x j ∪ visitBlocks b N r y m
  let X := visitLoad b N r x j
  let Y := visitLoad b N r y m
  let s := e/(2*A*K)*t*√(N*b)
  have hs : 0 ≤ s := by unfold s; positivity
  have hi : (I.card:ℝ) ≤ K/√(N*b) + K/√(N*b) := by
    have hc := Nat.cast_le (α:=ℝ) |>.mpr
      (card_union_le (visitBlocks b N r x j) (visitBlocks b N r y m))
    rw [Nat.cast_add] at hc
    exact hc.trans (add_le_add (hX r hr) (hY r hr))
  have hsmall : A*s*I.card ≤ e*t := by
    refine (mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ A*s)).trans_eq ?_
    unfold s
    field_simp
    ring
  have hx' : (e/J)*∑ i ∈ I, X i ≤ e*t := by
    rw [visitLoad_total (show visitBlocks b N r x j ⊆ I from subset_union_left)]
    exact (mul_le_mul_of_nonneg_left hj (by positivity : 0 ≤ e/J)).trans_eq (by field_simp)
  have hy' : (e/J)*∑ i ∈ I, Y i ≤ e*t := by
    rw [visitLoad_total (show visitBlocks b N r y m ⊆ I from subset_union_right)]
    exact (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ e/J)).trans_eq (by field_simp)
  have h₁ : e*t + A + (visitBoundary b N r y m).card ≤ 3*e*t := by
    linarith only [ha,hbd',Nat.cast_nonneg (α:=ℝ) (visitBoundary b N r x j).card]
  have h₂ : e*t + A + (visitBoundary b N r x j).card ≤ 3*e*t := by
    linarith only [ha,hbd',Nat.cast_nonneg (α:=ℝ) (visitBoundary b N r y m).card]
  refine (visit_tail (I:=I) (X:=X) (Y:=Y) hs hA (by positivity : 0 < e/J)
    (by positivity : 0 ≤ 3*e*t) (fun i _ => Nat.cast_nonneg _) (fun i _ => Nat.cast_nonneg _)
    (fun U _ => (h.blocks hx hy hb hA hN r U).trans (add_le_add h₁ le_rfl))
    (fun U _ => (h'.blocks hy hx hb hA hN r U).trans (add_le_add h₂ le_rfl))).trans ?_
  linarith only [hsmall,hx',hy']

theorem visitDomination.remainder (h : visitDomination x j y m b A (e*t))
    (h' : visitDomination y m x j b A (e*t)) (hx : Route S 0 L x j) (hy : Route S 0 L y m)
    (hb : 0 < b) (hA : 0 < A) (he : 0 < e) (ht : 0 < t) (hJ : 0 < J) (hK : 0 < K)
    (hj : (j:ℝ) ≤ J*t) (hm : (m:ℝ) ≤ J*t) (ha : A ≤ e*t)
    (hN : 0 < N) (hn : 4*J ≤ (N:ℝ)*e)
    (hX : ∀ r < N, ((visitBlocks b N r x j).card:ℝ) ≤ K/√(N*b))
    (hY : ∀ r < N, ((visitBlocks b N r y m).card:ℝ) ≤ K/√(N*b)) :
    ∃ r < N, visitRemainder b N r (e/(2*A*K)*t*√(N*b)) A (e/J) x j y m ≤ 22*e*t := by
  obtain ⟨r,hr,hbd⟩ := visit_nested_offset b x y hN ht hn hj hm
  exact ⟨r,hr,h.remainder_at h' hx hy hb hA he ht hJ hK hj hm ha hN hr
    (hbd N hN dvd_rfl) hX hY⟩

end OracleCount.GridCone
