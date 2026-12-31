module
public import GridCounts.StableReverseRun
public import GridCounts.StableReversePack
public import GridCounts.StableReverseThin
import Mathlib.Tactic

/-! # Counting bounded runs on the rival path

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
If the run contains enough optimal knots, charge its first knot to
the corresponding optimal bin. Otherwise a positive fraction of the
rival's edges have to be narrow. This second charge must have cost
independent of the run length.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {S : Set ℝ} {l r s H v : ℝ} {W : ℝ → ℝ} {x y : ℕ → ℝ}
  {j m i k M N C : ℕ}

private theorem Route.reverse_start (hx : Route S l r x j) (hy : Route S l r y m)
    (hi : i ∈ boundedStarts W H N y m x j) {b : ℕ} (hb : b ∈ Icc i (i+N))
    (ht : b ∉ deleteExceptions W s v y m) :
    ∃ a < j, b ∈ nearKnot W H s x a y m := by
  obtain ⟨_,he,hr⟩ := mem_filter.mp hi
  obtain ⟨hb,hb'⟩ := mem_Icc.mp hb
  obtain ⟨a,ha,h₁,h₂,h₃⟩ := hr.1 (b+1) (by omega) (by omega)
  have hm : b+1 < m := by
    apply (hy.mono.lt_iff_lt (by omega : b+1 ≤ m) (le_refl m)).mp
    rw [hy.right,← hx.right]
    exact h₂.trans_le (hx.mono.monotoneOn ha (le_refl j) ha)
  refine ⟨a,ha,mem_filter.mpr ⟨mem_range.mpr (by omega),h₁,h₂,h₃,?_⟩⟩
  exact le_of_not_gt fun h => ht (mem_filter.mpr ⟨mem_range.mpr (by omega),Or.inl h.le⟩)

private theorem Route.reverse_sparse (hx : Route S l r x j) (hy : Route S l r y m)
    (hi : i ∈ boundedStarts W H N y m x j)
    (hk : k < j) (hki : i ∈ nearKnot W H s x k y m)
    (hn : k ∉ boundedStarts W H M x j y m) (v : ℝ) :
    Icc i (i+N) \ deleteExceptions W s v y m ⊆
      ((Icc k (k+M) ∩ range j).biUnion fun a => nearKnot W H s x a y m) := by
  obtain ⟨_,hl,hr,_⟩ := mem_filter.mp hki
  have he := (mem_filter.mp hi).2.1
  intro b hb
  obtain ⟨hb,hb'⟩ := mem_sdiff.mp hb
  obtain ⟨a,ha,hb₀⟩ := hx.reverse_start hy hi hb hb'
  obtain ⟨_,h₁,h₂,_⟩ := mem_filter.mp hb₀
  obtain ⟨h₃,h₄⟩ := mem_Icc.mp hb
  have hl' : k < a+1 := (hx.mono.lt_iff_lt hk.le ha).mp <|
    (hl.trans_le (hy.mono.monotoneOn (by omega : i+1 ≤ m) (by omega : b+1 ≤ m)
      (by omega))).trans h₂
  have hr' : a ≤ k+M := by
    by_contra! h
    have h' : k+1+M ≤ j := by omega
    apply hn (hx.reverse_bounded hy hi h' hl hr ?_)
    exact (hx.mono.monotoneOn h' ha.le (by omega)).trans
      (h₁.le.trans (hy.mono.monotoneOn (by omega : b+1 ≤ m) he (by omega)))
  exact mem_biUnion.mpr ⟨a,mem_inter.mpr ⟨mem_Icc.mpr ⟨by omega,hr'⟩,mem_range.mpr ha⟩,hb₀⟩

theorem Route.reverse_bounded_le (hx : Route S l r x j) (hy : Route S l r y m)
    (hb : BestPath S (fee W id 0) x j) (hs : 0 < s) (hC : 0 < C)
    (hH : 4*H ≤ ((C:ℝ)*s)^2) (hN : 2*((M+1)*(2*C)) ≤ N) (v : ℝ) :
    (boundedStarts W H N y m x j).card ≤
      (boundedStarts W H M x j y m).card * (2*C) + 5*(deleteExceptions W s v y m).card := by
  let T := deleteExceptions W s v y m
  let B := boundedStarts W H M x j y m
  let V := boundedStarts W H N y m x j
  let F (I : Finset ℕ) := I.biUnion fun a => nearKnot W H s x a y m
  have hF (I : Finset ℕ) (h : I ⊆ range j) : (F I).card ≤ I.card*(2*C) := by
    refine card_biUnion_le.trans ((sum_le_sum (fun a ha =>
      hx.nearKnot_le hy hb (mem_range.mp (h ha)) hs hC hH)).trans ?_)
    rw [sum_const,smul_eq_mul]
  have hB := hF B (filter_subset _ _)
  let U := V \ (F B ∪ T)
  have hN' : 0 < N := lt_of_lt_of_le (by positivity) hN
  have hU : U.card ≤ 4*T.card := by
    refine many_thin_le hN' fun i hi => ?_
    obtain ⟨hi,hn⟩ := mem_sdiff.mp hi
    obtain ⟨k,hk,hki⟩ := hx.reverse_start hy hi (mem_Icc.mpr
      ⟨le_rfl,Nat.le_add_right i N⟩) (show i ∉ T from fun h => hn (mem_union_right _ h))
    have hkn : k ∉ B := fun h => hn (mem_union_left _ (mem_biUnion.mpr ⟨k,h,hki⟩))
    let I := Icc k (k+M) ∩ range j
    have hI : I.card ≤ M+1 := by
      refine (card_le_card (inter_subset_left (s₁ := Icc k (k+M)) (s₂ := range j))).trans ?_
      rw [Nat.card_Icc]
      omega
    have hp : (Icc i (i+N) \ T).card ≤ (M+1)*(2*C) :=
      (card_le_card (hx.reverse_sparse hy hi hk hki hkn v)).trans
        ((hF I (inter_subset_right ..)).trans (Nat.mul_le_mul_right _ hI))
    have hc := card_sdiff_add_card_inter (Icc i (i+N)) T
    rw [Nat.card_Icc] at hc
    omega
  have hV : V ⊆ (F B ∪ T) ∪ U := by
    intro i hi
    by_cases h : i ∈ F B ∪ T
    · exact mem_union_left _ h
    exact mem_union_right _ (mem_sdiff.mpr ⟨hi,h⟩)
  exact ((card_le_card hV).trans (card_union_le _ _)).trans
    ((Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add_right hB _)) hU).trans_eq
      (by unfold B T; ring))

end OracleCount.GridCone
