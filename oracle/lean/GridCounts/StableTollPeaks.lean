module
public import GridCounts.StableTollPeak
import Mathlib.Tactic

/-! # Charge excessive local savings by their common endpoint

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Take the earliest violation per endpoint to get disjoint segments.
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
variable {p s : ℕ} {y : ℕ → ℝ}

theorem tollPatches.strong {M : ℝ} (h : tollPatches S l W x j K v C M)
    (hx : Route S l r x j) (hs : (S ∩ Icc l r).Finite) (hC : 0 < C) (hK : 0 < K) :
    M < ((tollStrong (tollGain S l x (fee W id v)) j K C).card:ℝ) := by
  obtain ⟨I,s,p,hdis,hp,hM⟩ := h
  let T i := Finset.Ico (s i-2*p i) (s i-p i)
  have hd : (↑I : Set ℕ).PairwiseDisjoint T := by
    intro i hi k hk hn
    apply disjoint_left.mpr
    intro n hn₁ hn₂
    obtain ⟨hi₁,hi₂⟩ := mem_Ico.mp hn₁
    obtain ⟨hk₁,hk₂⟩ := mem_Ico.mp hn₂
    have he := hdis.2 i hi k hk hn
    dsimp only at he
    omega
  have hc : (I.biUnion T).card = ∑ i ∈ I, p i := by
    rw [card_biUnion hd]
    apply sum_congr rfl
    intro i hi
    have hle := (hp i hi).1.2.1
    unfold T
    rw [Nat.card_Ico]
    omega
  rw [← Nat.cast_sum,← hc] at hM
  refine hM.trans_le (Nat.cast_le.mpr (card_le_card ?_))
  intro n hn
  obtain ⟨i,hi,hm⟩ := mem_biUnion.mp hn
  exact (hp i hi).strong hx hs hC hK (mem_Ico.mp hm).1 (mem_Ico.mp hm).2.le

def tollWaste (S : Set ℝ) (l : ℝ) (W : ℝ → ℝ) (x : ℕ → ℝ) (j : ℕ) (v C : ℝ) :=
  (range j).filter fun i => ∃ b, tollPeak (tollGain S l x (fee W id v)) j (C/8) i b ∧
    i < b ∧ C/16*↑(b-i) ≤ tollLocal S W x i b v

theorem tollWaste.cover :
    let A := tollWaste S l W x j v C
    ∃ (I : Finset ℕ) (f : ℕ → ℕ), tollFamily I f id j ∧
      (A.card:ℝ) ≤ ∑ b ∈ I, (↑(b-f b):ℝ) ∧
      C/16*∑ b ∈ I, (↑(b-f b):ℝ) ≤ ∑ b ∈ I, tollLocal S W x (f b) b v := by
  intro A
  let G := tollGain S l x (fee W id v)
  let T b := (range j).filter fun i => tollPeak G j (C/8) i b ∧
    i < b ∧ C/16*↑(b-i) ≤ tollLocal S W x i b v
  let I := (range (j+1)).filter fun b => (T b).Nonempty
  let f b := if h : (T b).Nonempty then (T b).min' h else 0
  have hf (b) (hb : b ∈ I) : f b ∈ T b := by
    have hn := (mem_filter.mp hb).2
    simp only [f,dite_eq_left hn]
    exact min'_mem _ _
  refine ⟨I,f,tollPeak.family (G:=G) (c:=C/8) (fun b hb => ?_),?_,?_⟩
  · obtain ⟨_,h₁,h₂,_⟩ := mem_filter.mp (hf b hb)
    exact ⟨h₂,h₁⟩
  · have hin : A ⊆ I.biUnion (fun b => Finset.Ico (f b) b) := by
      intro i hi
      obtain ⟨hr,b,hb,hi',hd⟩ := mem_filter.mp hi
      have ht : i ∈ T b := mem_filter.mpr ⟨hr,hb,hi',hd⟩
      have hn : (T b).Nonempty := ⟨i,ht⟩
      have hj := hb.2.1
      refine mem_biUnion.mpr ⟨b,mem_filter.mpr ⟨mem_range.mpr (by omega),hn⟩,
        mem_Ico.mpr ⟨?_,hi'⟩⟩
      simp only [f,dite_eq_left hn]
      exact min'_le _ _ ht
    have hle := (card_le_card hin).trans card_biUnion_le
    simpa only [Nat.card_Ico,Nat.cast_sum] using (Nat.cast_le (α:=ℝ) |>.mpr hle)
  · rw [mul_sum]
    exact sum_le_sum fun b hb => (mem_filter.mp (hf b hb)).2.2.2

theorem tollTotal.waste (ht : tollTotal S W x j D v e) (hx : Route S l r x j)
    (hs : (S ∩ Icc l r).Finite) (hC : 0 < C)
    (hg : 16*tollGain S l x (fee W id v) j ≤ C*D) :
    C/16*((tollWaste S l W x j v C).card:ℝ) ≤ e*|v| := by
  obtain ⟨I,f,hi,hc,hg'⟩ := tollWaste.cover (S:=S) (l:=l) (x:=x) (j:=j) (W:=W) (v:=v) (C:=C)
  have hm := hg'.trans (hi.local_sum hx hs W v)
  have hlen : (∑ b ∈ I, (↑(b-f b):ℝ)) ≤ D := by
    apply le_of_mul_le_mul_left _ hC
    linarith only [hm,hg]
  exact (mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ C/16)).trans
    (hg'.trans (ht I f id hi hlen))

def tollStarts (S : Set ℝ) (l : ℝ) (W : ℝ → ℝ) (x : ℕ → ℝ) (j K : ℕ) (v C : ℝ) :=
  tollStrong (tollGain S l x (fee W id v)) j K C \ tollWaste S l W x j v C

theorem tollStarts.mem (hi : i ∈ tollStarts S l W x j K v C) :
    ∃ b, tollPeak (tollGain S l x (fee W id v)) j (C/8) i b ∧ i < b ∧
      C/16*↑(b-i) + C*K/2 < pinToll S l (x i) (x b) (fee W id v) := by
  obtain ⟨hh,hn⟩ := mem_sdiff.mp hi
  obtain ⟨hr,b,hb,hib,hg⟩ := mem_filter.mp hh
  have hle : tollLocal S W x i b v < C/16*↑(b-i) :=
    lt_of_not_ge fun h => hn (mem_filter.mpr ⟨hr,b,hb,hib,h⟩)
  refine ⟨b,hb,hib,?_⟩
  unfold tollLocal tollGain pinToll at *
  rw [← pathCost_add _ x (Nat.zero_le i) hib.le] at hg
  linarith only [hg,hle]

theorem tollPatches.starts {M : ℝ} (h : tollPatches S l W x j K v C M)
    (hx : Route S l r x j) (hs : (S ∩ Icc l r).Finite) (hC : 0 < C) (hK : 0 < K)
    (ht : tollTotal S W x j D v e) (hg : 16*tollGain S l x (fee W id v) j ≤ C*D)
    (he : 32*e*|v| ≤ C*M) :
    M/2 < ((tollStarts S l W x j K v C).card:ℝ) := by
  have hm := h.strong hx hs hC hK
  have hw := tollTotal.waste ht hx hs hC hg
  have hle : ((tollWaste S l W x j v C).card:ℝ) ≤ M/2 := by
    apply le_of_mul_le_mul_left _ hC
    linarith only [he,hw]
  have hc : ((tollStrong (tollGain S l x (fee W id v)) j K C).card:ℝ) ≤
      (tollStarts S l W x j K v C).card + ((tollWaste S l W x j v C).card:ℝ) := by
    rw [← Nat.cast_add]
    apply Nat.cast_le.mpr
    unfold tollStarts
    refine le_trans (card_le_card ?_) (card_union_le _ _)
    exact fun a ha => mem_union.mpr (or_iff_not_imp_right.mpr fun hn => mem_sdiff.mpr ⟨ha,hn⟩)
  linarith only [hm,hle,hc]

end OracleCount.GridCone
