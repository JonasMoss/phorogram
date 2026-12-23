module

public import SharpCount.CompletionSplit
import Mathlib.Tactic

/-! # Pieces around contacts

Let P be a completed partition, with the histogram of B and without contacts. Each contact x of B
is a knot of P between two occupied bins (u,x) and (x,v) of the same height. We call [u,v] the piece
of x. Observations and points that belong to pieces are counted, and every second piece is taken to
get disjoint pieces. -/

open Set
noncomputable section
@[expose] public section
namespace OracleCount.SharpCount
open GeneralPilot SharpRisk
variable {n : ℕ} {X : Fin n → ℝ} {B P : Bins} {x : ℝ}

/-- Two neighbouring bins (u,x) and (x,v) of P with the same height h > 0. -/
structure Piece (X : Fin n → ℝ) (P : Bins) (u x v h : ℝ) : Prop where
  left : (u,x) ∈ P
  right : (x,v) ∈ P
  pos : 0 < h
  mass_left : sampleMass X u x = h*(x-u)
  mass_right : sampleMass X x v = h*(v-x)

/-- Every contact of B is the middle of a piece of the completed partition. -/
theorem contact_piece (hP : FreePartition P) (hB : FreePartition B)
    (h0 : contacts X P = ∅)
    (hh : ∀ z ∈ Ico (0:ℝ) 1, histogram X P z = histogram X B z) (hx : x ∈ contacts X B) :
    ∃ u v h, Piece X P u x v h := by
  obtain ⟨e, he, ho, hxe, hg⟩ := hx
  obtain ⟨p0, p1, p2⟩ := hB.proper e he
  have hx0 : 0 < x := p0.trans_lt hxe.1
  have hx1 : x < 1 := hxe.2.trans_le p2
  have hpos : 0 < sampleHeight X e.1 e.2 := div_pos ho (sub_pos.mpr p1)
  -- the height of a bin of P that meets the bin e
  have key {b : ℝ × ℝ} (hb : b ∈ P) {z : ℝ} (hz : z ∈ Ico b.1 b.2) (hz' : z ∈ Ico e.1 e.2) :
      sampleHeight X b.1 b.2 = sampleHeight X e.1 e.2 := by
    rw [← hP.histogram_eq X hb hz, ← hB.histogram_eq X he hz',
      hh z ⟨p0.trans hz'.1, hz'.2.trans_le p2⟩]
  have mass {b : ℝ × ℝ} (hb : b ∈ P) (h : sampleHeight X b.1 b.2 = sampleHeight X e.1 e.2) :
      sampleMass X b.1 b.2 = sampleHeight X e.1 e.2*(b.2-b.1) := by
    rw [← h, sampleHeight, div_mul_cancel₀ _ (sub_pos.mpr (hP.proper b hb).2.1).ne']
  obtain ⟨r, hr, hxr⟩ := hP.covers x ⟨hx0.le, hx1⟩
  have hr1 := key hr hxr ⟨hxe.1.le, hxe.2⟩
  have hrx : r.1 = x := by
    by_contra hne
    have hlt : r.1 < x := lt_of_le_of_ne hxr.1 hne
    have hm : x ∈ contacts X P := by
      refine ⟨r, hr, ?_, ⟨hlt, hxr.2⟩, ?_⟩
      · rw [mass hr hr1]; exact mul_pos hpos (sub_pos.mpr (hP.proper r hr).2.1)
      · rw [gap_congr hh ⟨hx0.le, hx1.le⟩, hg]
    rw [h0] at hm; exact hm
  -- the last bin that starts before x ends at x
  obtain ⟨b, hb, hb0⟩ := hP.covers 0 ⟨le_rfl, one_pos⟩
  obtain ⟨l, hl, hmax⟩ := Finset.exists_max_image (P.filter fun b => b.1 < x) Prod.fst
    ⟨b, Finset.mem_filter.mpr ⟨hb, hb0.1.trans_lt hx0⟩⟩
  obtain ⟨hl, hlx⟩ := Finset.mem_filter.mp hl
  have hl2 : l.2 ≤ x := by
    rcases hP.sep l hl r hr with h | h | h
    · rw [h, hrx] at hlx; exact (lt_irrefl _ hlx).elim
    · rwa [hrx] at h
    · exact (hlx.not_ge (hxr.2.le.trans h)).elim
  have hl1 := (hP.proper l hl).2.1
  have hl3 : l.2 = x := by
    by_contra hne
    have hlt : l.2 < x := lt_of_le_of_ne hl2 hne
    obtain ⟨g, hg, hg1⟩ := hP.next hl (hlt.trans hx1)
    have := hmax g (Finset.mem_filter.mpr ⟨hg, hg1.trans_lt hlt⟩)
    linarith
  have hz : max l.1 e.1 < x := max_lt hlx hxe.1
  have hl4 := key hl (z := max l.1 e.1) ⟨le_max_left _ _, hz.trans_eq hl3.symm⟩
    ⟨le_max_right _ _, hz.trans hxe.2⟩
  have ml := mass hl hl4
  have mr := mass hr hr1
  rw [hl3] at ml
  rw [hrx] at mr
  refine ⟨l.1, r.2, sampleHeight X e.1 e.2, ?_, ?_, hpos, ml, mr⟩
  · rw [← hl3]; exact hl
  · rw [← hrx]; exact hr

/-! ### Order and counting -/

section Family
variable {N : Finset ℝ} {u v h : ℝ → ℝ}

theorem Piece.lt (hP : FreePartition P) {u v h : ℝ} (p : Piece X P u x v h) :
    0 ≤ u ∧ u < x ∧ x < v ∧ v ≤ 1 :=
  ⟨(hP.proper _ p.left).1, (hP.proper _ p.left).2.1, (hP.proper _ p.right).2.1,
    (hP.proper _ p.right).2.2⟩

/-- The next contact lies outside the piece. -/
theorem Piece.order (hP : FreePartition P) {u v h u' y v' h' : ℝ} (p : Piece X P u x v h)
    (q : Piece X P u' y v' h') (hxy : x < y) : v ≤ y ∧ x ≤ u' := by
  have h1 := p.lt hP
  have h2 := q.lt hP
  constructor
  · rcases hP.sep _ p.right _ q.right with h | h | h
    · simp only [Prod.mk.injEq] at h; linarith
    · exact h
    · simp only at h; linarith
  · rcases hP.sep _ p.left _ q.left with h | h | h
    · simp only [Prod.mk.injEq] at h; linarith
    · exact h
    · simp only at h; linarith

/-- If each contact owns a bin of P with an observation of the kind Q, there are at most as many
contacts as such observations. -/
theorem card_le_obs (hP : FreePartition P) (b : ℝ → ℝ × ℝ) (hb : ∀ x ∈ N, b x ∈ P)
    (hinj : (N : Set ℝ).InjOn b) {Q : Fin n → Prop}
    (hQ : ∀ x ∈ N, ∃ i, X i ∈ Ico (b x).1 (b x).2 ∧ Q i) : N.card ≤ {i | Q i}.ncard := by
  rcases N.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simp
  have : Nonempty (Fin n) := ⟨(hQ x₀ hx₀).choose⟩
  choose! j hj hQj using hQ
  rw [← ncard_coe_finset]
  refine ncard_le_ncard_of_injOn j (fun x hx => hQj x (Finset.mem_coe.mp hx))
    (fun x hx y hy hxy => hinj hx hy ?_) (toFinite _)
  by_contra hne
  have h1 := hj x hx
  rw [hxy] at h1
  exact Set.disjoint_left.mp (hP.disjoint (hb x hx) (hb y hy) hne) h1 (hj y hy)

theorem card_le_right (hP : FreePartition P) (hN : ∀ x ∈ N, Piece X P (u x) x (v x) (h x))
    {Q : Fin n → Prop} (hQ : ∀ x ∈ N, ∃ i, X i ∈ Ico x (v x) ∧ Q i) :
    N.card ≤ {i | Q i}.ncard :=
  card_le_obs hP (fun x => (x, v x)) (fun x hx => (hN x hx).right)
    (fun _ _ _ _ h => congrArg Prod.fst h) hQ

theorem card_le_left (hP : FreePartition P) (hN : ∀ x ∈ N, Piece X P (u x) x (v x) (h x))
    {Q : Fin n → Prop} (hQ : ∀ x ∈ N, ∃ i, X i ∈ Ico (u x) x ∧ Q i) :
    N.card ≤ {i | Q i}.ncard :=
  card_le_obs hP (fun x => (u x, x)) (fun x hx => (hN x hx).left)
    (fun _ _ _ _ h => congrArg Prod.snd h) hQ

/-- A point lies in at most three pieces. -/
theorem card_point (hP : FreePartition P) (hN : ∀ x ∈ N, Piece X P (u x) x (v x) (h x)) (t : ℝ) :
    (N.filter fun x => t ∈ Icc (u x) (v x)).card ≤ 3 := by
  classical
  have one (Q : ℝ → Prop) [DecidablePred Q] (hQ : ∀ x ∈ N, ∀ y ∈ N, x < y → Q x → Q y → False) :
      (N.filter Q).card ≤ 1 := by
    refine Finset.card_le_one.mpr fun x hx y hy => ?_
    obtain ⟨hx, qx⟩ := Finset.mem_filter.mp hx
    obtain ⟨hy, qy⟩ := Finset.mem_filter.mp hy
    rcases lt_trichotomy x y with h | h | h
    · exact (hQ x hx y hy h qx qy).elim
    · exact h
    · exact (hQ y hy x hx h qy qx).elim
  have h1 := one (fun x => t ∈ Ico (u x) x) fun x hx y hy hxy qx qy =>
    absurd ((hN x hx).order hP (hN y hy) hxy).2 (not_le.mpr (qy.1.trans_lt qx.2))
  have h2 := one (fun x => t ∈ Ico x (v x)) fun x hx y hy hxy qx qy =>
    absurd ((hN x hx).order hP (hN y hy) hxy).1 (not_le.mpr (qy.1.trans_lt qx.2))
  have h3 := one (fun x => t = v x) fun x hx y hy hxy qx qy => by
    have := ((hN x hx).order hP (hN y hy) hxy).1
    have := ((hN y hy).lt hP).2.2.1
    linarith
  have hsub : (N.filter fun x => t ∈ Icc (u x) (v x)) ⊆ (N.filter fun x => t ∈ Ico (u x) x) ∪
      ((N.filter fun x => t ∈ Ico x (v x)) ∪ N.filter fun x => t = v x) := by
    intro x hx
    simp only [Finset.mem_union, Finset.mem_filter] at hx ⊢
    obtain ⟨hx, h4, h5⟩ := hx
    rcases lt_or_ge t x with h | h
    · exact .inl ⟨hx, h4, h⟩
    rcases h5.lt_or_eq with h' | h'
    · exact .inr (.inl ⟨hx, h, h'⟩)
    · exact .inr (.inr ⟨hx, h'⟩)
  refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
  have := Nat.add_le_add h1 ((Finset.card_union_le _ _).trans (Nat.add_le_add h2 h3))
  exact this

/-- Every second element of a finite set. Between two of them there is another element. -/
theorem exists_half (N : Finset ℝ) : ∃ M ⊆ N, N.card ≤ 2*M.card ∧
    ∀ x ∈ M, ∀ y ∈ M, x < y → ∃ z ∈ N, x < z ∧ z < y := by
  classical
  induction hk : N.card using Nat.strong_induction_on generalizing N with
  | _ k ih =>
    rcases N.eq_empty_or_nonempty with rfl | hne
    · exact ⟨∅, subset_rfl, by simp at hk; omega, by simp⟩
    set a := N.min' hne
    have ha : a ∈ N := N.min'_mem hne
    have hc := Finset.card_erase_of_mem ha
    have hpos := Finset.card_pos.mpr hne
    rcases (N.erase a).eq_empty_or_nonempty with h1 | hne'
    · refine ⟨{a}, by simpa using ha, ?_, ?_⟩
      · rw [h1] at hc; simp at hc ⊢; omega
      · intro x hx y hy hxy
        rw [Finset.mem_singleton] at hx hy
        rw [hx, hy] at hxy; exact (lt_irrefl _ hxy).elim
    set b := (N.erase a).min' hne'
    have hb : b ∈ N.erase a := (N.erase a).min'_mem hne'
    have hbN := Finset.mem_of_mem_erase hb
    have hab : a < b := lt_of_le_of_ne (N.min'_le _ hbN) (Finset.ne_of_mem_erase hb).symm
    have hc' := Finset.card_erase_of_mem hb
    have hpos' := Finset.card_pos.mpr hne'
    obtain ⟨M, hM, hMc, hMo⟩ := ih ((N.erase a).erase b).card (by omega) _ rfl
    have big {y : ℝ} (hy : y ∈ M) : b < y := by
      have h2 := hM hy
      exact lt_of_le_of_ne ((N.erase a).min'_le _ (Finset.mem_of_mem_erase h2))
        (Finset.ne_of_mem_erase h2).symm
    have haM : a ∉ M := fun h => (big h).not_gt hab
    refine ⟨insert a M, ?_, ?_, ?_⟩
    · exact Finset.insert_subset ha
        (hM.trans ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _)))
    · rw [Finset.card_insert_of_notMem haM]; omega
    · intro x hx y hy hxy
      rcases Finset.mem_insert.mp hx with rfl | hx
      · rcases Finset.mem_insert.mp hy with rfl | hy
        · exact (lt_irrefl _ hxy).elim
        · exact ⟨b, hbN, hab, big hy⟩
      · rcases Finset.mem_insert.mp hy with rfl | hy
        · exact ((hab.trans (big hx)).not_gt hxy).elim
        · obtain ⟨z, hz, h3⟩ := hMo x hx y hy hxy
          exact ⟨z, Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz), h3⟩

/-- Half of the pieces are disjoint. -/
theorem exists_disjoint (hP : FreePartition P) (hN : ∀ x ∈ N, Piece X P (u x) x (v x) (h x)) :
    ∃ M ⊆ N, N.card ≤ 2*M.card ∧ ∀ x ∈ M, ∀ y ∈ M, x < y → v x ≤ u y := by
  obtain ⟨M, hM, h1, h2⟩ := exists_half N
  refine ⟨M, hM, h1, fun x hx y hy hxy => ?_⟩
  obtain ⟨z, hz, h3, h4⟩ := h2 x hx y hy hxy
  exact ((hN x (hM hx)).order hP (hN z hz) h3).1.trans
    ((hN z hz).order hP (hN y (hM hy)) h4).2

end Family

end OracleCount.SharpCount
