module
public import GridCounts.StableBlock
import Mathlib.Tactic

/-! # Covering starts of bounded disjoint runs

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
A run through an empty block permits a profitable split. Otherwise
the first block has a short half, contains a crowded bin or contributes
to a positive contact level followed by unsuccessful trials.
-/

open Finset
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

def boundedStarts (W : ℝ → ℝ) (H : ℝ) (M : ℕ)
    (x : ℕ → ℝ) (j : ℕ) (y : ℕ → ℝ) (m : ℕ) :=
  (range j).filter fun i => i+1+M ≤ j ∧ stripRun H W x (i+1) (i+1+M) y m

namespace BlockSpec

variable {P : BlockSpec} {W : ℝ → ℝ} {x y : ℕ → ℝ} {i j m : ℕ}

private def overlap (d : ℕ) (T : Finset ℕ) :=
  (range d).biUnion fun a => T.image fun k => k-a

private theorem overlap_le (d : ℕ) (T : Finset ℕ) :
    (overlap d T).card ≤ d*T.card := by
  refine card_biUnion_le.trans ((sum_le_sum fun a (_ : a ∈ range d) =>
    show (T.image fun k => k-a).card ≤ T.card from card_image_le).trans ?_)
  rw [sum_const, card_range, smul_eq_mul]

private theorem overlap_mono {d : ℕ} {A B : Finset ℕ} (h : A ⊆ B) :
    overlap d A ⊆ overlap d B := by
  intro i hi
  obtain ⟨v,hv,hi⟩ := mem_biUnion.mp hi
  exact mem_biUnion.mpr ⟨v,hv,image_mono _ h hi⟩

private theorem points_uncrowded {H : ℝ} {C : ℕ} (hj : i+P.d ≤ j)
    (hc : i ∉ overlap P.d (crowdedBins P.hu H C W x j)) :
    (P.points H W x i).card ≤ P.d*C := by
  have h (v) (hv : v ∈ Ico i (i+P.d)) :
      (stripPoints P.hu H W (x v) (x (v+1))).card ≤ C := by
    obtain ⟨hil,hvr⟩ := mem_Ico.mp hv
    by_contra! hlt
    exact hc (mem_biUnion.mpr ⟨v-i,mem_range.mpr (by omega),mem_image.mpr
      ⟨v,mem_filter.mpr ⟨mem_range.mpr (by omega),hlt.le⟩,by omega⟩⟩)
  refine card_biUnion_le.trans ((sum_le_sum h).trans ?_)
  rw [sum_const, Nat.card_Ico, Nat.add_sub_cancel_left, smul_eq_mul]

private theorem no_clear (hd : 2 ≤ P.d)
    (hi : i ∈ boundedStarts W P.H ((P.J+1)*P.d) x j y m)
    (hn : i ∉ stripStarts P.u P.H P.D ((P.J+1)*P.d) W x j y m)
    (v : ℕ) (hv : v ≤ P.J) : ¬ P.clear W x j (i+1+v*P.d) := by
  intro h
  obtain ⟨hi,hj,hr⟩ := mem_filter.mp hi
  have hb : i+1+v*P.d+P.d ≤ i+1+(P.J+1)*P.d := by
    rw [Nat.succ_mul]
    have := Nat.mul_le_mul_right P.d hv
    omega
  exact hn (mem_filter.mpr ⟨hi,hj,hr,_,_,_,Nat.le_add_right _ _,hb,h.hole hd⟩)

private theorem bounded_level {a C : ℕ} (ha : 0 < a) (hd : P.d = 2*a)
    (hB : P.B = P.d*C) (hj : (j:ℝ) ≤ P.cap)
    (hi : i ∈ boundedStarts W P.H ((P.J+1)*P.d) x j y m)
    (hn : i ∉ stripStarts P.u P.H P.D ((P.J+1)*P.d) W x j y m)
    (hr : blockReady P.D P.d x (i+1))
    (hc : i+1 ∉ overlap P.d (crowdedBins P.hu P.H C W x j ∪
      crowdedBins P.hu P.wide ((3*P.n+1)*C) W x j)) :
    i+1 ∈ (range P.B).biUnion fun r => P.level W x j (r+1) := by
  have hd' : 2 ≤ P.d := by omega
  have hab := (mem_filter.mp hi).2.1
  rw [Nat.succ_mul] at hab
  have h₀ : i+1+P.d ≤ j := by omega
  have hl : P.later W x j (i+1) := fun v _ hv => no_clear hd' hi hn v hv
  have hne : (P.points P.H W x (i+1)).Nonempty := by
    refine ne_empty_iff_nonempty.mp fun he => (no_clear hd' hi hn 0 (Nat.zero_le _)) ?_
    rw [zero_mul,add_zero]
    exact ⟨h₀,hr,he⟩
  have hleft : i+1 ∉ overlap P.d (crowdedBins P.hu P.H C W x j) :=
    fun h => hc (overlap_mono subset_union_left h)
  have hright : i+1 ∉ overlap P.d (crowdedBins P.hu P.wide ((3*P.n+1)*C) W x j) :=
    fun h => hc (overlap_mono subset_union_right h)
  have hw : (P.points P.wide W x (i+1)).card ≤ (3*P.n+1)*P.B :=
    (points_uncrowded h₀ hright).trans_eq (by rw [hB]; ring)
  have h₁ := (points_uncrowded h₀ hleft).trans_eq hB.symm
  have h₂ := card_pos.mpr hne
  exact mem_biUnion.mpr ⟨(P.points P.H W x (i+1)).card-1,mem_range.mpr (by omega),
    mem_filter.mpr ⟨mem_range.mpr (by omega),h₀,hj,hr,hl,hw,by omega⟩⟩

theorem bounded_le {S : Set ℝ} {l r : ℝ} (hx : Route S l r x j) (W : ℝ → ℝ)
    (y : ℕ → ℝ) (m : ℕ) {a C : ℕ} (ha : 0 < a) (hd : P.d = 2*a) (hB : P.B = P.d*C)
    (hj : (j:ℝ) ≤ P.cap) {s : ℝ} (hs : 0 < s) (hD : 2*P.D ≤ (a:ℝ)*s) (v : ℝ) :
    let M := (P.J+1)*P.d
    (boundedStarts W P.H M x j y m).card ≤
      (stripStarts P.u P.H P.D M W x j y m).card + 8*((deleteExceptions W s v x j).card+1) +
      P.d*((crowdedBins P.hu P.H C W x j).card +
        (crowdedBins P.hu P.wide ((3*P.n+1)*C) W x j).card) +
      ∑ r ∈ range P.B, (P.level W x j (r+1)).card := by
  intro M
  let E := stripStarts P.u P.H P.D M W x j y m
  let U := boundedStarts W P.H M x j y m
  let T := (range j).filter fun i => i+2*a ≤ j ∧ ¬ blockReady P.D (2*a) x i
  let F := crowdedBins P.hu P.H C W x j ∪ crowdedBins P.hu P.wide ((3*P.n+1)*C) W x j
  let L := (range P.B).biUnion fun r => P.level W x j (r+1)
  have hmap : (U \ E).card ≤ (T ∪ overlap P.d F ∪ L).card := by
    refine card_le_card_of_injOn Nat.succ ?_ Nat.succ_injective.injOn
    intro i hi
    obtain ⟨hi,hn⟩ := mem_sdiff.mp hi
    have h₀ := (mem_filter.mp hi).2.1
    unfold M at h₀
    rw [Nat.succ_mul] at h₀
    by_cases hr : blockReady P.D P.d x (i+1)
    · by_cases hc : i+1 ∈ overlap P.d F
      · exact mem_union_left _ (mem_union_right _ hc)
      exact mem_union_right _ (bounded_level ha hd hB hj hi hn hr hc)
    exact mem_union_left _ (mem_union_left _
      (mem_filter.mpr ⟨mem_range.mpr (by omega),by omega,by rwa [← hd]⟩))
  have hc := hmap.trans ((card_union_le _ _).trans
    (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add
      (hx.blockShort_le W v hs ha hD) ((overlap_le _ F).trans
        (Nat.mul_le_mul_left _ (card_union_le _ _))))) card_biUnion_le))
  have hcov : U ⊆ E ∪ (U \ E) := by
    intro i hi
    by_cases h : i ∈ E
    · exact mem_union_left _ h
    exact mem_union_right _ (mem_sdiff.mpr ⟨hi,h⟩)
  simpa only [Nat.add_assoc] using ((card_le_card hcov).trans
    ((card_union_le _ _).trans (Nat.add_le_add_left hc E.card)))

end BlockSpec
end OracleCount.GridCone
