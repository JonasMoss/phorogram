module

public import SharpCount.Completion
import Mathlib.Tactic

/-! # The completed partition

Lemma 1. A contact is a zero of the count gap inside an occupied bin. Adding a knot at a contact
leaves the histogram unchanged and raises the number of occupied bins by one. After adding all of
them, every occupied bin has exactly one up-crossing. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.SharpCount
open GeneralPilot SharpRisk
variable {n : ℕ} {X : Fin n → ℝ} {B C : Bins} {l r x y : ℝ}

/-- Zeros of the gap in the interior of an occupied bin. -/
def contacts (X : Fin n → ℝ) (B : Bins) : Set ℝ :=
  {x | ∃ e ∈ B, 0 < sampleMass X e.1 e.2 ∧ x ∈ Ioo e.1 e.2 ∧ gap X B x = 0}

/-- A bin has at most one contact for each value of the count. -/
theorem contacts_finite (hB : FreePartition B) (hX : ∀ i, 0 ≤ X i) : (contacts X B).Finite := by
  classical
  refine Set.Finite.subset (Finset.finite_toSet (B.biUnion fun e =>
    (Finset.range (n+1)).image fun j : ℕ =>
      e.1 + ((j:ℝ) - countLt X e.1) / (n * sampleHeight X e.1 e.2))) ?_
  rintro x ⟨e, he, ho, hx, h0⟩
  have hlr := (hB.proper e he).2.1
  rw [gap_bin hB hX he (Ioo_subset_Icc_self hx), sub_eq_zero, binCount] at h0
  have h1 : 0 < (n:ℝ) * sampleHeight X e.1 e.2 := by
    have := binCount_strict ho hlr hlr
    unfold binCount at this
    have h2 := sub_pos.mpr hlr
    by_contra! h3
    nlinarith
  refine Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨e, he, Finset.mem_image.mpr
    ⟨countLt X x, Finset.mem_range.mpr (Nat.lt_succ_of_le (countLt_le X x)), ?_⟩⟩)
  rw [h0, add_sub_cancel_left, mul_div_cancel_right₀ _ h1.ne']; ring

/-- Sums over the bins after one split. -/
theorem split_sum {M : Type*} [AddCommMonoid M] (hB : FreePartition B) (he : (l,r) ∈ B)
    (hlx : l < x) (hxr : x < r) (φ : ℝ × ℝ → M) :
    ∑ e ∈ splitBin B l x r, φ e + φ (l,r) = ∑ e ∈ B, φ e + (φ (l,x) + φ (x,r)) := by
  have h1 : (l,x) ∉ B := fun hm => by
    rcases hB.sep _ hm _ he with h | h | h
    · simp only [Prod.mk.injEq, true_and] at h; linarith
    · simp only at h; linarith
    · simp only at h; linarith
  have h2 : (x,r) ∉ B := fun hm => by
    rcases hB.sep _ hm _ he with h | h | h
    · simp only [Prod.mk.injEq, and_true] at h; linarith
    · simp only at h; linarith
    · simp only at h; linarith
  have h3 : (l,x) ∉ insert (x,r) (B.erase (l,r)) := by simp [h1, hlx.ne]
  have h4 : (x,r) ∉ B.erase (l,r) := by simp [h2]
  rw [splitBin, Finset.sum_insert h3, Finset.sum_insert h4, ← Finset.add_sum_erase B _ he]
  abel

/-- At a contact both parts of the bin have the height of the bin. -/
theorem contact_heights (hB : FreePartition B) (hX : ∀ i, 0 ≤ X i) (he : (l,r) ∈ B)
    (hx : x ∈ Ioo l r) (h0 : gap X B x = 0) :
    sampleHeight X l x = sampleHeight X l r ∧ sampleHeight X x r = sampleHeight X l r := by
  have hlr := hx.1.trans hx.2
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [sampleHeight, sampleMass]
  have hn' : (n:ℝ) ≠ 0 := by positivity
  have h1 := gap_bin hB hX he (Ioo_subset_Icc_self hx)
  rw [h0] at h1
  simp only [binCount] at h1
  have h2 := mul_sampleMass X hx.1.le
  have h3 := mul_sampleMass X hx.2.le
  have h4 := mul_sampleMass X hlr.le
  have w1 := (sub_pos.mpr hx.1).ne'
  have w2 := (sub_pos.mpr hx.2).ne'
  have w3 := (sub_pos.mpr hlr).ne'
  have h5 : (r - l) * (n * sampleHeight X l r) = n * sampleMass X l r := by
    unfold sampleHeight; field_simp
  constructor
  · rw [sampleHeight, div_eq_iff w1]
    refine mul_left_cancel₀ hn' ?_
    linear_combination h2 - h1
  · rw [sampleHeight, div_eq_iff w2]
    refine mul_left_cancel₀ hn' ?_
    linear_combination h3 - h4 - h5 + h1

/-- **One added knot.** -/
theorem split_contact (hB : FreePartition B) (hX : ∀ i, 0 ≤ X i) (he : (l,r) ∈ B)
    (ho : 0 < sampleMass X l r) (hx : x ∈ Ioo l r) (h0 : gap X B x = 0) :
    FreePartition (splitBin B l x r) ∧
      (∀ z ∈ Ico (0:ℝ) 1, histogram X (splitBin B l x r) z = histogram X B z) ∧
      contacts X (splitBin B l x r) = contacts X B \ {x} ∧
      occupied X (splitBin B l x r) = occupied X B + 1 ∧
      ∀ k : ℕ, sizeCount X (splitBin B l x r) k ≤ sizeCount X B k + 2 ∧
        sizeCount X B k ≤ sizeCount X (splitBin B l x r) k + 1 := by
  have hS := hB.split he hx.1 hx.2 trivial
  obtain ⟨e1, e2⟩ := contact_heights hB hX he hx h0
  have hlr := hx.1.trans hx.2
  have hh : 0 < sampleHeight X l r := div_pos ho (sub_pos.mpr hlr)
  have o1 : 0 < sampleMass X l x := by
    by_contra! h
    exact (div_nonpos_of_nonpos_of_nonneg h (sub_pos.mpr hx.1).le).not_gt (e1.trans_gt hh)
  have o2 : 0 < sampleMass X x r := by
    by_contra! h
    exact (div_nonpos_of_nonpos_of_nonneg h (sub_pos.mpr hx.2).le).not_gt (e2.trans_gt hh)
  have m1 : (l,x) ∈ splitBin B l x r := by simp [splitBin]
  have m2 : (x,r) ∈ splitBin B l x r := by simp [splitBin]
  have m3 {e : ℝ × ℝ} (h : e ∈ B) (hne : e ≠ (l,r)) : e ∈ splitBin B l x r := by
    simp [splitBin, h, hne]
  have hH : ∀ z ∈ Ico (0:ℝ) 1, histogram X (splitBin B l x r) z = histogram X B z := by
    intro z hz
    obtain ⟨e, hm, hze⟩ := hB.covers z hz
    rw [hB.histogram_eq X hm hze]
    by_cases h : e = (l,r)
    · subst h
      rcases lt_or_ge z x with h' | h'
      · rw [hS.histogram_eq X m1 ⟨hze.1, h'⟩]; exact e1
      · rw [hS.histogram_eq X m2 ⟨h', hze.2⟩]; exact e2
    · exact hS.histogram_eq X (m3 hm h) hze
  have hgap {e : ℝ × ℝ} (h : e ∈ B) {y : ℝ} (hy : y ∈ Ioo e.1 e.2) :
      gap X (splitBin B l x r) y = gap X B y := by
    have hp := hB.proper e h
    exact gap_congr hH ⟨hp.1.trans hy.1.le, hy.2.le.trans hp.2.2⟩
  refine ⟨hS, hH, ?_, ?_, fun k => ?_⟩
  · ext y
    constructor
    · rintro ⟨e, hm, hoe, hy, hg⟩
      simp only [splitBin, Finset.mem_insert] at hm
      rcases hm with rfl | rfl | hm
      · have hy' : y ∈ Ioo l r := ⟨hy.1, hy.2.trans hx.2⟩
        exact ⟨⟨_, he, ho, hy', by rw [← hgap he hy']; exact hg⟩, hy.2.ne⟩
      · have hy' : y ∈ Ioo l r := ⟨hx.1.trans hy.1, hy.2⟩
        exact ⟨⟨_, he, ho, hy', by rw [← hgap he hy']; exact hg⟩, hy.1.ne'⟩
      · obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hm
        refine ⟨⟨e, hm, hoe, hy, by rw [← hgap hm hy]; exact hg⟩, fun h => ?_⟩
        rw [mem_singleton_iff] at h
        subst h
        rcases hB.sep _ hm _ he with h' | h' | h'
        · exact hne h'
        · exact (hy.2.trans_le h').not_gt hx.1
        · exact (hx.2.trans_le h').not_gt hy.1
    · rintro ⟨⟨e, hm, hoe, hy, hg⟩, hne⟩
      rw [← hgap hm hy] at hg
      by_cases h : e = (l,r)
      · subst h
        rcases lt_or_gt_of_ne (show y ≠ x from hne) with h' | h'
        · exact ⟨_, m1, o1, ⟨hy.1, h'⟩, hg⟩
        · exact ⟨_, m2, o2, ⟨h', hy.2⟩, hg⟩
      · exact ⟨e, m3 hm h, hoe, hy, hg⟩
  · have := split_sum hB he hx.1 hx.2 fun e => if 0 < sampleMass X e.1 e.2 then 1 else 0
    simp only [ho, o1, o2, ite_true] at this
    simp only [occupied, Finset.card_filter]
    omega
  · have := split_sum hB he hx.1 hx.2 fun e => if (n:ℝ) * sampleMass X e.1 e.2 = k then 1 else 0
    simp only [sizeCount, Finset.card_filter]
    split_ifs at this <;> omega

/-- Add all contacts, one after the other. -/
theorem completion_aux (hX : ∀ i, 0 ≤ X i) (q : ℕ) : ∀ B, FreePartition B →
    (contacts X B).ncard = q → ∃ C, FreePartition C ∧
      (∀ x ∈ Ico (0:ℝ) 1, histogram X C x = histogram X B x) ∧ contacts X C = ∅ ∧
      occupied X C = occupied X B + q ∧
      (∀ k : ℕ, sizeCount X C k ≤ sizeCount X B k + 2*q ∧
        sizeCount X B k ≤ sizeCount X C k + q) ∧
      ∀ e ∈ C, ∃ d ∈ B, d.1 ≤ e.1 ∧ e.2 ≤ d.2 := by
  induction q with
  | zero =>
    intro B hB hq
    exact ⟨B, hB, fun _ _ => rfl, (ncard_eq_zero (contacts_finite hB hX)).mp hq, by simp,
      by simp, fun e he => ⟨e, he, le_rfl, le_rfl⟩⟩
  | succ q ih =>
    intro B hB hq
    obtain ⟨x, hxc⟩ := nonempty_of_ncard_ne_zero (s := contacts X B) (by omega)
    obtain ⟨⟨l, r⟩, he, ho, hx, h0⟩ := id hxc
    simp only at hx ho
    obtain ⟨h1, h2, h3, h4, h5⟩ := split_contact hB hX he ho hx h0
    obtain ⟨C, c1, c2, c3, c4, c5, c6⟩ := ih _ h1 (by
      rw [h3, ncard_sdiff_singleton_of_mem hxc, hq, Nat.add_sub_cancel])
    refine ⟨C, c1, fun z hz => (c2 z hz).trans (h2 z hz), c3, by omega, fun k => ?_,
      fun e hm => ?_⟩
    · have := h5 k; have := c5 k; omega
    · obtain ⟨d, hd, d1, d2⟩ := c6 e hm
      simp only [splitBin, Finset.mem_insert] at hd
      rcases hd with rfl | rfl | hd
      · exact ⟨_, he, d1, d2.trans hx.2.le⟩
      · exact ⟨_, he, hx.1.le.trans d1, d2⟩
      · exact ⟨d, (Finset.mem_erase.mp hd).2, d1, d2⟩

/-- **The completed partition.** It has no contact, and its count exceeds that of B by the number
of contacts of B. Its bins refine the bins of B. -/
theorem exists_noContact (hB : FreePartition B) (hX : ∀ i, 0 ≤ X i) :
    ∃ C, FreePartition C ∧ (∀ x ∈ Ico (0:ℝ) 1, histogram X C x = histogram X B x) ∧
      contacts X C = ∅ ∧ occupied X C = occupied X B + (contacts X B).ncard ∧
      (∀ k : ℕ, sizeCount X C k ≤ sizeCount X B k + 2*(contacts X B).ncard ∧
        sizeCount X B k ≤ sizeCount X C k + (contacts X B).ncard) ∧
      ∀ e ∈ C, ∃ d ∈ B, d.1 ≤ e.1 ∧ e.2 ≤ d.2 :=
  completion_aux hX _ B hB rfl

/-! ### One up-crossing in each occupied bin -/

/-- Up-crossings only depend on the histogram. -/
theorem ups_eq_of_histogram (hX : ∀ i, X i ∈ Ioo (0:ℝ) 1)
    (h : ∀ x ∈ Ico (0:ℝ) 1, histogram X C x = histogram X B x) (I : Set ℝ) :
    ups X C I = ups X B I := by
  unfold ups
  congr 1
  ext i
  simp only [mem_ofPred_eq, gap_congr h (Ioo_subset_Icc_self (hX i))]

/-- An empty bin has no observation. -/
theorem occupied_of_mem {i : Fin n} {e : ℝ × ℝ} (h : X i ∈ Ico e.1 e.2) :
    0 < sampleMass X e.1 e.2 := by
  have hn : 0 < n := i.pos
  rw [sampleMass_card]
  refine div_pos ?_ (by exact_mod_cast hn)
  exact_mod_cast Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩

/-- Without contacts there is exactly one up-crossing in each occupied bin. -/
theorem noContact_unique (hC : FreePartition C) (hX : ∀ i, 0 ≤ X i) (hi : Function.Injective X)
    (h0 : contacts X C = ∅) {e : ℝ × ℝ} (he : e ∈ C) (ho : 0 < sampleMass X e.1 e.2) :
    ∃! i, X i ∈ Ico e.1 e.2 ∧ gap X C (X i) ∈ Ioc (-1:ℝ) 0 := by
  obtain ⟨i, h1⟩ := bin_exists_up hC hX hi he ho
  refine ⟨i, h1, fun j h2 => ?_⟩
  by_contra hne
  obtain ⟨z, hz, h3⟩ := bin_zero hC hX hi he hne h2 h1
  exact (h0 ▸ (⟨e, he, ho, hz, h3⟩ : z ∈ contacts X C) : z ∈ (∅ : Set ℝ))

/-- **The up-crossings and the occupied bins correspond to each other.** Here b i is the bin of
observation i. -/
theorem exists_index (hC : FreePartition C) (hX : ∀ i, X i ∈ Ioo (0:ℝ) 1)
    (hi : Function.Injective X) (h0 : contacts X C = ∅) :
    ∃ b : Fin n → ℝ × ℝ, (∀ i, b i ∈ C ∧ X i ∈ Ico (b i).1 (b i).2) ∧
      InjOn b {i | gap X C (X i) ∈ Ioc (-1:ℝ) 0} ∧
      ∀ e ∈ C, 0 < sampleMass X e.1 e.2 → ∃ i, gap X C (X i) ∈ Ioc (-1:ℝ) 0 ∧ b i = e := by
  have hX0 (i) : 0 ≤ X i := (hX i).1.le
  choose b hb hm using fun i => hC.covers (X i) ⟨(hX i).1.le, (hX i).2⟩
  refine ⟨b, fun i => ⟨hb i, hm i⟩, fun i h1 j h2 hij => ?_, fun e he ho => ?_⟩
  · exact (noContact_unique hC hX0 hi h0 (hb i) (occupied_of_mem (hm i))).unique
      ⟨hm i, h1⟩ ⟨hij ▸ hm j, h2⟩
  · obtain ⟨i, h1, h2⟩ := bin_exists_up hC hX0 hi he ho
    refine ⟨i, h2, ?_⟩
    by_contra hne
    exact Set.disjoint_left.mp (hC.disjoint (hb i) he hne) (hm i) h1

/-- Counting occupied bins with a property is counting up-crossings. -/
theorem index_card {b : Fin n → ℝ × ℝ}
    (h1 : ∀ i, b i ∈ C ∧ X i ∈ Ico (b i).1 (b i).2)
    (h2 : InjOn b {i | gap X C (X i) ∈ Ioc (-1:ℝ) 0})
    (h3 : ∀ e ∈ C, 0 < sampleMass X e.1 e.2 → ∃ i, gap X C (X i) ∈ Ioc (-1:ℝ) 0 ∧ b i = e)
    (P : ℝ × ℝ → Prop) :
    {e | e ∈ C ∧ 0 < sampleMass X e.1 e.2 ∧ P e}.ncard =
      {i | gap X C (X i) ∈ Ioc (-1:ℝ) 0 ∧ P (b i)}.ncard := by
  have h4 : InjOn b {i | gap X C (X i) ∈ Ioc (-1:ℝ) 0 ∧ P (b i)} := h2.mono fun i hi => hi.1
  rw [← h4.ncard_image]
  congr 1
  ext e
  constructor
  · rintro ⟨he, ho, hp⟩
    obtain ⟨i, hi, rfl⟩ := h3 e he ho
    exact ⟨i, ⟨hi, hp⟩, rfl⟩
  · rintro ⟨i, ⟨hi, hp⟩, rfl⟩
    exact ⟨(h1 i).1, occupied_of_mem (h1 i).2, hp⟩

theorem occupied_ncard (X : Fin n → ℝ) (C : Bins) :
    occupied X C = {e | e ∈ C ∧ 0 < sampleMass X e.1 e.2}.ncard := by
  classical
  rw [occupied, ← ncard_coe_finset]
  congr 1; ext e; simp

/-- A partition without contacts has as many occupied bins as up-crossings. -/
theorem noContact_card (hC : FreePartition C) (hX : ∀ i, X i ∈ Ioo (0:ℝ) 1)
    (hi : Function.Injective X) (h0 : contacts X C = ∅) : occupied X C = ups X C univ := by
  obtain ⟨b, h1, h2, h3⟩ := exists_index hC hX hi h0
  have := index_card h1 h2 h3 fun _ => True
  simp only [and_true] at this
  simp only [occupied_ncard, this, ups, mem_univ, true_and]

/-- **Up-crossings are occupied bins plus contacts**, for every partition. -/
theorem ups_eq (hB : FreePartition B) (hX : ∀ i, X i ∈ Ioo (0:ℝ) 1)
    (hi : Function.Injective X) : ups X B univ = occupied X B + (contacts X B).ncard := by
  obtain ⟨C, h1, h2, h3, h4, -⟩ := exists_noContact hB fun i => (hX i).1.le
  rw [← h4, noContact_card h1 hX hi h3, ups_eq_of_histogram hX h2]

/-- A partition with the histogram of B and the count of the completion has no contact. -/
theorem noContact_of_card (hC : FreePartition C) (hX : ∀ i, X i ∈ Ioo (0:ℝ) 1)
    (hi : Function.Injective X) (h : ∀ x ∈ Ico (0:ℝ) 1, histogram X C x = histogram X B x)
    (hc : occupied X C = ups X B univ) : contacts X C = ∅ := by
  have h1 := ups_eq hC hX hi
  rw [ups_eq_of_histogram hX h, ← hc] at h1
  exact (ncard_eq_zero (contacts_finite hC fun i => (hX i).1.le)).mp (by omega)

/-- **Lemma 1.** -/
theorem exists_completion {B : Bins} (hB : FreePartition B)
    (hX : ∀ i, X i ∈ Ioo (0:ℝ) 1) (hi : Function.Injective X) :
    ∃ C, FreePartition C ∧ (∀ x ∈ Ico (0:ℝ) 1, histogram X C x = histogram X B x) ∧
      occupied X C = ups X B univ ∧ occupied X B ≤ occupied X C ∧
      ∀ k : ℕ, 1 ≤ k → |(sizeCount X B k : ℝ) - sizeCount X C k| ≤
        2 * ((occupied X C : ℝ) - occupied X B) := by
  obtain ⟨C, h1, h2, h3, h4, h5, -⟩ := exists_noContact hB fun i => (hX i).1.le
  refine ⟨C, h1, h2, ?_, by omega, fun k _ => ?_⟩
  · rw [noContact_card h1 hX hi h3, ups_eq_of_histogram hX h2]
  · obtain ⟨h6, h7⟩ := h5 k
    have h6' : (sizeCount X C k : ℝ) ≤ sizeCount X B k + 2*(contacts X B).ncard := by
      exact_mod_cast h6
    have h7' : (sizeCount X B k : ℝ) ≤ sizeCount X C k + (contacts X B).ncard := by
      exact_mod_cast h7
    have h8 : (0:ℝ) ≤ (contacts X B).ncard := by positivity
    rw [h4, abs_le]
    push_cast
    constructor <;> linarith

/-! ### Comparison on an interval -/

/-- Sets that differ by at most one element have nearly the same size. -/
theorem ncard_le_add_one {ι : Type*} [Finite ι] {s t : Set ι} (h : (s \ t).Subsingleton) :
    s.ncard ≤ t.ncard + 1 := by
  have h1 := ncard_le_ncard_sdiff_add_ncard s t
  have h2 := ncard_le_one_iff_subsingleton.mpr h
  omega

/-- On an interval the up-crossings and the occupied bins of the completed partition that start
there differ by at most one. -/
theorem ups_interval (hC : FreePartition C) (hX : ∀ i, X i ∈ Ioo (0:ℝ) 1)
    (hi : Function.Injective X) (h0 : contacts X C = ∅) {I : Set ℝ} (hI : I.OrdConnected) :
    ups X C I ≤ {e | e ∈ C ∧ 0 < sampleMass X e.1 e.2 ∧ e.1 ∈ I}.ncard + 1 ∧
      {e | e ∈ C ∧ 0 < sampleMass X e.1 e.2 ∧ e.1 ∈ I}.ncard ≤ ups X C I + 1 := by
  obtain ⟨b, h1, h2, h3⟩ := exists_index hC hX hi h0
  rw [index_card h1 h2 h3 fun e => e.1 ∈ I, ups]
  have hord {i j : Fin n} (hgi : gap X C (X i) ∈ Ioc (-1:ℝ) 0)
      (hgj : gap X C (X j) ∈ Ioc (-1:ℝ) 0) (hij : X i < X j) : (b i).2 ≤ (b j).1 := by
    rcases hC.sep _ (h1 i).1 _ (h1 j).1 with h | h | h
    · exact (hij.ne (congrArg X (h2 hgi hgj h))).elim
    · exact h
    · exact ((h1 j).2.2.trans_le (h.trans (h1 i).2.1)).not_gt hij |>.elim
  constructor
  · refine ncard_le_add_one ?_
    rintro i ⟨⟨hiI, hgi⟩, hi'⟩ j ⟨⟨hjI, hgj⟩, hj'⟩
    simp only [mem_ofPred_eq, not_and] at hi' hj'
    by_contra hne
    rcases lt_or_gt_of_ne (hi.ne hne) with h | h
    · exact hj' hgj (hI.out hiI hjI ⟨(h1 i).2.2.le.trans (hord hgi hgj h), (h1 j).2.1⟩)
    · exact hi' hgi (hI.out hjI hiI ⟨(h1 j).2.2.le.trans (hord hgj hgi h), (h1 i).2.1⟩)
  · refine ncard_le_add_one ?_
    rintro i ⟨⟨hgi, hiI⟩, hi'⟩ j ⟨⟨hgj, hjI⟩, hj'⟩
    simp only [mem_ofPred_eq, not_and'] at hi' hj'
    by_contra hne
    rcases lt_or_gt_of_ne (hi.ne hne) with h | h
    · exact hi' hgi (hI.out hiI hjI ⟨(h1 i).2.1, (h1 i).2.2.le.trans (hord hgi hgj h)⟩)
    · exact hj' hgj (hI.out hjI hiI ⟨(h1 j).2.1, (h1 j).2.2.le.trans (hord hgj hgi h)⟩)

end OracleCount.SharpCount
