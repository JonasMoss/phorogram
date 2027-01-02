module
public import GridCounts.StableTollOverlapClose
public import GridCounts.StableRampRun
import Mathlib.Tactic

/-! # Packing sliding windows that contain a wide edge

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
A marked time cell charges only edges wholly inside a fourfold interval.
Each such edge can belong to at most K sliding windows.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {S : Set ℝ} {r v γ H P d e : ℝ} {W : ℝ → ℝ}
    {x y z : ℕ → ℝ} {j m a b i k K : ℕ}

def tollEdges (x : ℕ → ℝ) (j : ℕ) (d e : ℝ) (k : ℕ) :=
  (range j).filter fun i => k*d-d ≤ x i ∧ x (i+1) ≤ ((k:ℝ)+3)*d ∧ e ≤ x (i+1)-x i

theorem Route.toll_edges (hx : Route S 0 r x j) (hd : 0 < d) (e : ℝ) (k : ℕ) :
    ((tollEdges x j d e k).card:ℝ)*e ≤ 4*d := by
  let I := tollEdges x j d e k
  rcases I.eq_empty_or_nonempty with h|h
  · change (I.card:ℝ)*e ≤ 4*d
    rw [h,card_empty,Nat.cast_zero,zero_mul]
    positivity
  let a := I.min' h
  let b := I.max' h
  have ha : a ∈ I := min'_mem I h
  have hb : b ∈ I := max'_mem I h
  have hj := mem_range.mp (mem_filter.mp hb).1
  have hab : a ≤ b := min'_le _ _ hb
  calc
    _ = ∑ _i ∈ I, e := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ i ∈ I, (x (i+1)-x i) := sum_le_sum fun i hi => (mem_filter.mp hi).2.2.2
    _ ≤ ∑ i ∈ Finset.Ico a (b+1), (x (i+1)-x i) := by
      apply sum_le_sum_of_subset_of_nonneg
      · exact fun i hi => mem_Ico.mpr ⟨min'_le _ _ hi,Nat.lt_succ_of_le (le_max' _ _ hi)⟩
      exact fun i hi _ => sub_nonneg.mpr (hx.inc i ((mem_Ico.mp hi).2.trans_le hj)).le
    _ ≤ 4*d := by
      rw [sum_Ico_sub x (Nat.le_succ_of_le hab)]
      have h₁ : k*d-d ≤ x a := (mem_filter.mp ha).2.1
      have h₂ : x (b+1) ≤ ((k:ℝ)+3)*d := (mem_filter.mp hb).2.2.1
      linarith only [h₁,h₂]

def tollEdgeStarts (I : Finset ℕ) (x : ℕ → ℝ) (j K : ℕ) (d e : ℝ) :=
  I.biUnion fun k => (tollEdges x j d e k).biUnion fun i => Finset.Ico (i+1-K) (i+1)

theorem Route.toll_edge_starts (hx : Route S 0 r x j) (hd : 0 < d) (he : 0 < e)
    (I : Finset ℕ) (K : ℕ) :
    ((tollEdgeStarts I x j K d e).card:ℝ) ≤ (I.card:ℝ)*(4*d/e*K) := by
  let U k := (tollEdges x j d e k).biUnion fun i => Finset.Ico (i+1-K) (i+1)
  have hu (k : ℕ) : ((U k).card:ℝ) ≤ 4*d/e*K := by
    have h : (U k).card ≤ (tollEdges x j d e k).card * K := by
      refine card_biUnion_le.trans ?_
      rw [← smul_eq_mul,← sum_const]
      exact sum_le_sum fun i _ => by rw [Nat.card_Ico]; omega
    refine (Nat.cast_le.mpr h).trans ?_
    rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right ((le_div_iff₀ he).mpr (hx.toll_edges hd e k)) (by positivity)
  have h : (tollEdgeStarts I x j K d e).card ≤ ∑ k ∈ I, (U k).card := card_biUnion_le
  refine (Nat.cast_le.mpr h).trans ?_
  rw [Nat.cast_sum,← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun k _ => hu k

theorem Route.toll_edge_mem (hx : Route S 0 r x j) {I : Finset ℕ}
    (ha : a ∈ rampStarts I d x j) (hspan : x (a+K)-x a ≤ d) (hb : a+K ≤ j)
    (hai : a ≤ i) (hi : i < a+K) (hw : e ≤ x (i+1)-x i) :
    a ∈ tollEdgeStarts I x j K d e := by
  obtain ⟨_,k,hk,hl,hr⟩ := mem_filter.mp ha
  have hj := hi.trans_le hb
  refine mem_biUnion.mpr ⟨k,hk,mem_biUnion.mpr ⟨i,?_,mem_Ico.mpr (by omega)⟩⟩
  refine mem_filter.mpr ⟨mem_range.mpr hj,hl.trans (hx.mono.monotoneOn (hai.trans hj.le) hj.le hai),
    (hx.mono.monotoneOn hj hb hi).trans ?_,hw⟩
  linarith only [hr,hspan]

end OracleCount.GridCone
