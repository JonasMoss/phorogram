module
public import GridCounts.StableTollTotalProb
import Mathlib.Tactic

/-! # A maximal inequality for savings on all intervals through a knot

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Choose disjoint intervals in decreasing order of width. Three times
the width plus one covers every index removed at that step.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {G : ℕ → ℝ} {j K i a b d m n : ℕ} {C : ℝ}
variable {S : Set ℝ} {l r v H D e : ℝ} {x : ℕ → ℝ} {W : ℝ → ℝ}

theorem tollFamily.cover {I : Finset ℕ} {f g : ℕ → ℕ}
    (hi : ∀ i ∈ I, f i ≤ i ∧ i ≤ g i ∧ f i < g i ∧ g i ≤ j) :
    ∃ J ⊆ I, tollFamily J f g j ∧ (I.card:ℝ) ≤ 4*∑ i ∈ J, (↑(g i-f i):ℝ) := by
  let w i := g i-f i
  induction I using Finset.strongInductionOn with
  | _ I ih =>
    rcases I.eq_empty_or_nonempty with rfl|h
    · exact ⟨∅,Subset.rfl,by simp [tollFamily],by simp⟩
    obtain ⟨i,hii,hmax⟩ := exists_max_image I w h
    obtain ⟨_,_,hlt,hj⟩ := hi i hii
    let A (k : ℕ) := g k < f i ∨ g i < f k
    let T := I.filter A
    have hnot : i ∉ T := by simp [T,A,not_lt.mpr hlt.le]
    have ht : T ⊂ I := ssubset_iff_of_subset (filter_subset _ _) |>.mpr ⟨i,hii,hnot⟩
    obtain ⟨J,hJ,hdis,hbound⟩ := ih T ht (fun k h => hi k (ht.1 h))
    have hsep (k) (hh : k ∈ J) : g k < f i ∨ g i < f k := (mem_filter.mp (hJ hh)).2
    refine ⟨insert i J,insert_subset hii (hJ.trans ht.1),⟨?_,?_⟩,?_⟩
    · intro k h
      exact (hi k (insert_subset hii (hJ.trans ht.1) h)).2.2
    · intro k h₁ m h₂ hne
      rcases mem_insert.mp h₁ with rfl|hkJ <;> rcases mem_insert.mp h₂ with rfl|hmJ
      · exact (hne rfl).elim
      · exact (hsep _ hmJ).symm
      · exact hsep _ hkJ
      · exact hdis.2 _ hkJ _ hmJ hne
    have hsub : I.filter (fun k => ¬ A k) ⊆ Finset.Icc (f i-w i) (g i+w i) := by
      intro k h
      obtain ⟨hk,hn⟩ := mem_filter.mp h
      obtain ⟨hl,hr,_⟩ := hi k hk
      have hw := hmax k hk
      unfold A at hn
      apply mem_Icc.mpr
      unfold w at *
      omega
    have hcard := card_le_card hsub
    rw [Nat.card_Icc] at hcard
    have hlen : (I.card:ℝ) ≤ T.card+4*↑(g i-f i) := by
      have he : T.card + (I.filter fun k => ¬ A k).card = I.card := card_filter_add_card_filter_not ..
      unfold w at hcard
      exact_mod_cast (show I.card ≤ T.card + 4*(g i-f i) by omega)
    rw [sum_insert (fun h => hnot (hJ h))]
    linarith only [hbound,hlen]

def tollMaximal (S : Set ℝ) (W : ℝ → ℝ) (x : ℕ → ℝ) (j : ℕ) (v C : ℝ) :=
  (range (j+1)).filter fun i => ∃ a b, a ≤ i ∧ i ≤ b ∧ a < b ∧ b ≤ j ∧
    C*↑(b-a) < tollLocal S W x a b v

theorem tollTotal.maximal (h : tollTotal S W x j D v e) (hx : Route S 0 r x j)
    (hs : (S ∩ Icc 0 r).Finite) (hC : 0 < C)
    (hg : tollGain S 0 x (fee W id v) j ≤ C*D) :
    C*((tollMaximal S W x j v C).card:ℝ) ≤ 4*(e*|v|) := by
  let I := tollMaximal S W x j v C
  choose! f g hf using fun i (hi : i ∈ I) => (mem_filter.mp hi).2
  obtain ⟨J,hJ,hdis,hcard⟩ := tollFamily.cover (I:=I) (f:=f) (g:=g) (j:=j)
    (fun i hi => by obtain ⟨hl,hr,ht,hb,_⟩ := hf i hi; exact ⟨hl,hr,ht,hb⟩)
  have hsum : C*(∑ i ∈ J, (↑(g i-f i):ℝ)) ≤ ∑ i ∈ J, tollLocal S W x (f i) (g i) v := by
    rw [mul_sum]
    exact sum_le_sum fun i hi => (hf i (hJ hi)).2.2.2.2.le
  have hd := le_of_mul_le_mul_left (hsum.trans ((hdis.local_sum hx hs W v).trans hg)) hC
  refine (mul_le_mul_of_nonneg_left hcard hC.le).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hsum.trans (h J f g hdis hd)) (by norm_num)

theorem tollMaximal.outside (hi : i ∉ tollMaximal S W x j v C)
    (ha : a ≤ i) (hb : i < b) (hj : b ≤ j) :
    tollLocal S W x a b v ≤ C*↑(b-a) :=
  le_of_not_gt fun hn => hi (mem_filter.mpr
    ⟨mem_range.mpr (Nat.lt_succ_of_le (hb.le.trans hj)),a,b,ha,hb.le,ha.trans_lt hb,hj,hn⟩)

end OracleCount.GridCone
