module

public import HaarRisk.KnotRefitBlock
public import HaarRisk.KnotListFit
import Mathlib.Tactic

/-! # One count for all candidate partitions

See oracle/notes/knot-noise.md, "A uniform gap for independent refitting"
and "Unequal widths and spare length". Pay for a successful block by a
feasible score improvement or by a bin that is far from the reference.
A single long bin can meet many blocks. -/

noncomputable section
@[expose] public section
namespace OracleCount.Knot.Free.Refit
open Finset ListGap
variable {n : ℕ} {d δ L p : ℝ} {B : Bins} {Y : ℝ → ℝ}

def deficit (Y : ℝ → ℝ) (δ L p : ℝ) (B : Bins) :=
  optimum δ L p Y - score Y p B

theorem deficit_nonneg (hd : 0 < δ) (hL : 0 ≤ L) (hp : 0 ≤ p) (hY : Continuous Y)
    (hB : Valid δ L B) : 0 ≤ deficit Y δ L p B :=
  sub_nonneg.mpr (le_ciSup (bounded hd hL hp hY) (⟨B,hB⟩ : {B // Valid δ L B}))

private theorem simultaneous (hd : 0 < d) (hδ : 0 < δ) (hp : 0 ≤ p) (hY : Continuous Y)
    (hB : Valid δ L B) (hn : (n:ℝ)*(26*d) ≤ L)
    (I : Finset (Fin n)) (hI : ∀ j ∈ I, Success Y ((j:ℝ)*(26*d)) d 12 ∧
      EvenBlock ((j:ℝ)*(26*d)) d B) :
    (I.card:ℝ) ≤ d * deficit Y δ L p B := by
  suffices H : ∃ C, Valid δ L C ∧ score Y p B + I.card*(1/d) ≤ score Y p C ∧
      ∀ j ∉ I, Same ((j:ℝ)*(26*d)) d B C by
    obtain ⟨C,hC,h,_⟩ := H
    have hL : 0 ≤ L := le_trans (by positivity) hn
    have hc : score Y p C ≤ optimum δ L p Y :=
      le_ciSup (bounded hδ hL hp hY) (⟨C,hC⟩ : {B // Valid δ L B})
    rw [mul_one_div] at h
    rw [mul_comm, ← div_le_iff₀ hd]
    unfold deficit
    linarith only [h,hc]
  induction I using Finset.induction_on with
  | empty => exact ⟨B,hB,by simp,fun _ _ _ _ _ => Iff.rfl⟩
  | @insert i I hi ih =>
    obtain ⟨C,hC,hsc,hagree⟩ := ih (fun j hj => hI j (mem_insert_of_mem hj))
    obtain ⟨hs,he⟩ := hI i (mem_insert_self ..)
    have hb : (i:ℝ)+1 ≤ n := by exact_mod_cast i.isLt
    obtain ⟨D,hD,hsd,hout⟩ := improve hd hp (by positivity)
      (by linarith [mul_le_mul_of_nonneg_right hb hd.le]) hB he hs hC (hagree i hi)
    refine ⟨D,hD,?_,?_⟩
    · rw [card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
      linarith only [hsc,hsd]
    intro j hj t ht ht'
    obtain ⟨hne,hj'⟩ := not_or.mp (mt mem_insert.mpr hj)
    exact (hagree j hj' t ht ht').trans (hout t (separate hd (Ne.symm hne) ht ht')).symm

private theorem span {l r T : ℝ} (hT : 0 < T) (hl : l ≤ r)
    (s : Finset (Fin n)) (hs : ∀ i ∈ s, l < (i:ℝ)*T+T ∧ (i:ℝ)*T < r) :
    (s.card:ℝ)*T ≤ (r-l)+2*T := by
  rcases s.eq_empty_or_nonempty with h|h
  · rw [h,card_empty,Nat.cast_zero,zero_mul]; linarith
  let i := s.min' h
  let j := s.max' h
  have hmin : i ∈ s := min'_mem s h
  have hmax : j ∈ s := max'_mem s h
  have hc : s.card ≤ j.val+1-i.val := by
    rw [← Nat.card_Ico]
    exact card_le_card_of_injOn Fin.val
      (fun x hx => mem_Ico.mpr ⟨min'_le s _ hx,Nat.lt_succ_of_le (le_max' s _ hx)⟩)
      (fun _ _ _ _ he => Fin.ext he)
  have hc' : (s.card:ℝ)+(i:ℝ) ≤ (j:ℝ)+1 := by
    have hij : i.val ≤ j.val := min'_le s _ hmax
    exact_mod_cast (show s.card+i.val ≤ j.val+1 by omega)
  linarith only [mul_le_mul_of_nonneg_right hc' hT.le,(hs i hmin).1,(hs j hmax).2]

/-- A weighted count valid simultaneously for all prices, floors and fits. -/
theorem count (hd : 0 < d) (hδ : 0 < δ) (hp : 0 ≤ p) (hY : Continuous Y)
    (hB : Valid δ L B) (hn : (n:ℝ)*(26*d) ≤ L)
    (S : Finset (Fin n)) (hs : ∀ j ∈ S, Success Y ((j:ℝ)*(26*d)) d 12)
    (f : ℝ → ℝ) (hf : ∀ w, δ ≤ w → 0 ≤ f w)
    (hw : ∀ w, δ ≤ w → ¬Regular d w → w+52*d ≤ f w) :
    (S.card:ℝ)*(26*d) ≤ 26*d^2*deficit Y δ L p B + ∑ e ∈ B, f (e.2-e.1) := by
  classical
  let I := S.filter fun i : Fin n => EvenBlock ((i:ℝ)*(26*d)) d B
  let J (e : ℝ × ℝ) := S.filter fun i : Fin n => ¬Regular d (e.2-e.1) ∧
    e.1 < (i:ℝ)*(26*d)+26*d ∧ (i:ℝ)*(26*d) < e.2
  have hc := simultaneous hd hδ hp hY hB hn I fun i hi =>
    ⟨hs _ (mem_filter.mp hi).1,(mem_filter.mp hi).2⟩
  have hsub : S ⊆ I ∪ B.biUnion J := by
    intro i hi
    by_cases h : EvenBlock ((i:ℝ)*(26*d)) d B
    · exact mem_union_left _ (mem_filter.mpr ⟨hi,h⟩)
    unfold EvenBlock at h
    push Not at h
    obtain ⟨e,he,h1,h2,h3⟩ := h
    exact mem_union_right _ (mem_biUnion.mpr ⟨e,he,mem_filter.mpr ⟨hi,h3,h1,h2⟩⟩)
  have hc' : (S.card:ℝ) ≤ I.card + ∑ e ∈ B, ((J e).card:ℝ) := by
    exact_mod_cast (card_le_card hsub).trans
      ((card_union_le ..).trans (Nat.add_le_add_left (card_biUnion_le ..) _))
  have hj (e) (he : e ∈ B) : ((J e).card:ℝ)*(26*d) ≤ f (e.2-e.1) := by
    rcases (J e).eq_empty_or_nonempty with h|⟨i,hi⟩
    · simpa [h] using hf _ (hB.2 _ he)
    exact (span (by positivity : 0 < 26*d) (hB.1.proper e he).2.1.le (J e)
      (fun _ hi => (mem_filter.mp hi).2.2)).trans (by
        linarith only [hw _ (hB.2 _ he) (mem_filter.mp hi).2.1])
  have hsum := sum_le_sum hj
  rw [← sum_mul] at hsum
  linarith only [hsum,mul_le_mul_of_nonneg_right hc' hd.le,
    mul_le_mul_of_nonneg_right hc hd.le]

end OracleCount.Knot.Free.Refit
