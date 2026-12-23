module

public import H1Counts.Main

/-! # Many replacements at once

A partition may be changed on several disjoint intervals between knots at the same time. The gains
add up, so their sum is at most the excess loss of the partition. -/

open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.SharpCount

variable {n : ℕ} {f : ℝ → ℝ} {X : Fin n → ℝ} {P C : Bins} {l r : ℝ}

/-- One replacement. Knots and bins away from the interval stay. -/
theorem exists_replace (f : ℝ → ℝ) (X : Fin n → ℝ) (h : FreePartition P) (hl : 0 ≤ l)
    (hlr : l < r) (hr : r ≤ 1) (hk : OracleCount.IsKnot P l) (hk' : OracleCount.IsKnot P r)
    (hp : Patch (fun _ => True) l r C) :
    ∃ Q, FreePartition Q ∧
      lossOf f X Q = lossOf f X P - (lossOf f X (insideBins P l r) - lossOf f X C) ∧
      ∀ u v, u < v → v ≤ l ∨ r ≤ u → OracleCount.IsKnot P u → OracleCount.IsKnot P v →
        OracleCount.IsKnot Q u ∧ OracleCount.IsKnot Q v ∧ insideBins Q u v = insideBins P u v := by
  let L := insideBins P 0 l
  let M := insideBins P l r
  let R := insideBins P r 1
  have h0 : OracleCount.IsKnot P 0 := fun e he ht => (ht.not_ge (h.proper _ he).1).elim
  have h1 : OracleCount.IsKnot P 1 := fun e he _ => (h.proper _ he).2.2
  have hL := h.inside_patch le_rfl (hlr.le.trans hr) h0 hk
  have hM := h.inside_patch hl hr hk hk'
  have hR := h.inside_patch (hl.trans hlr.le) le_rfl hk' h1
  have heq : L ∪ M ∪ R = P := by
    ext e
    simp only [L, M, R, insideBins, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ((h'|h')|h') <;> exact h'.1
    · intro he
      rcases lt_or_ge e.1 l with ht | ht
      · exact Or.inl (Or.inl ⟨he, (h.proper _ he).1, hk e he ht⟩)
      rcases lt_or_ge e.1 r with ht' | ht'
      · exact Or.inl (Or.inr ⟨he, ht, hk' e he ht'⟩)
      · exact Or.inr ⟨he, ht', (h.proper _ he).2.2⟩
  have hLM := hL.append hM hl hlr.le
  have hLC := hL.append hp hl hlr.le
  have hnew := hLC.append hR (hl.trans hlr.le) hr
  have hloss := hLM.lossOf_append hR f X
  rw [hL.lossOf_append hM] at hloss
  change lossOf f X (L ∪ M ∪ R) = _ at hloss
  rw [heq] at hloss
  have hmem (e : ℝ × ℝ) : e ∈ L ∪ C ∪ R ↔ (e ∈ P ∧ e.2 ≤ l) ∨ e ∈ C ∨ (e ∈ P ∧ r ≤ e.1) := by
    simp only [L, R, insideBins, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ((h'|h')|h')
      · exact Or.inl ⟨h'.1, h'.2.2⟩
      · exact Or.inr (Or.inl h')
      · exact Or.inr (Or.inr ⟨h'.1, h'.2.1⟩)
    · rintro (h'|h'|h')
      · exact Or.inl (Or.inl ⟨h'.1, (h.proper _ h'.1).1, h'.2⟩)
      · exact Or.inl (Or.inr h')
      · exact Or.inr ⟨h'.1, h'.2, (h.proper _ h'.1).2.2⟩
  have hkn (x : ℝ) (hx : x ≤ l ∨ r ≤ x) (hxk : OracleCount.IsKnot P x) :
      OracleCount.IsKnot (L ∪ C ∪ R) x := by
    intro e he hlt
    rcases (hmem e).mp he with ⟨h', -⟩ | h' | ⟨h', -⟩
    · exact hxk e h' hlt
    · have := hp.proper e h'
      rcases hx with hx | hx <;> linarith
    · exact hxk e h' hlt
  refine ⟨L ∪ C ∪ R, ⟨hnew.proper, hnew.knots, hnew.sep, hnew.covers⟩, ?_, ?_⟩
  · rw [hLC.lossOf_append hR, hL.lossOf_append hp, hloss]; ring
  · intro u v huv hd hu hv
    refine ⟨hkn u (hd.imp_left fun h => (huv.le.trans h)) hu,
      hkn v (hd.imp_right fun h => h.trans huv.le) hv, ?_⟩
    ext e
    simp only [insideBins, Finset.mem_filter] at hmem ⊢
    refine ⟨fun ⟨he, h2, h3⟩ => ⟨?_, h2, h3⟩, fun ⟨he, h2, h3⟩ => ⟨(hmem e).mpr ?_, h2, h3⟩⟩
    · rcases (hmem e).mp he with ⟨h', -⟩ | h' | ⟨h', -⟩
      · exact h'
      · have := hp.proper e h'
        rcases hd with hd | hd <;> linarith
      · exact h'
    · rcases hd with hd | hd
      · exact Or.inl ⟨he, h3.trans hd⟩
      · exact Or.inr (Or.inr ⟨he, hd.trans h2⟩)

/-- **Gains add up.** K is a lower bound for the loss of all partitions. -/
theorem gains_le {ι : Type*} {K : ℝ} (hK : ∀ Q, FreePartition Q → K ≤ lossOf f X Q)
    {l r : ι → ℝ} {C : ι → Bins} (F : Finset ι) (h : FreePartition P)
    (hF : ∀ i ∈ F, 0 ≤ l i ∧ l i < r i ∧ r i ≤ 1 ∧ OracleCount.IsKnot P (l i) ∧
      OracleCount.IsKnot P (r i) ∧ Patch (fun _ => True) (l i) (r i) (C i))
    (hd : ∀ i ∈ F, ∀ j ∈ F, i ≠ j → r i ≤ l j ∨ r j ≤ l i) :
    ∑ i ∈ F, (lossOf f X (insideBins P (l i) (r i)) - lossOf f X (C i)) ≤ lossOf f X P - K := by
  classical
  induction F using Finset.induction_on generalizing P with
  | empty => simpa using hK P h
  | insert i F hi ih =>
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hF i (Finset.mem_insert_self _ _)
    obtain ⟨Q, hQ, hl, hq⟩ := exists_replace f X h h1 h2 h3 h4 h5 h6
    have key (j) (hj : j ∈ F) := hq (l j) (r j) (hF j (Finset.mem_insert_of_mem hj)).2.1
      (hd j (Finset.mem_insert_of_mem hj) i (Finset.mem_insert_self _ _)
        fun e => hi (e ▸ hj)) (hF j (Finset.mem_insert_of_mem hj)).2.2.2.1
      (hF j (Finset.mem_insert_of_mem hj)).2.2.2.2.1
    have h7 := ih hQ (fun j hj => by
        obtain ⟨a1, a2, a3, -, -, a6⟩ := hF j (Finset.mem_insert_of_mem hj)
        exact ⟨a1, a2, a3, (key j hj).1, (key j hj).2.1, a6⟩)
      (fun j hj k hk => hd j (Finset.mem_insert_of_mem hj) k (Finset.mem_insert_of_mem hk))
    rw [Finset.sum_insert hi]
    rw [Finset.sum_congr rfl fun j hj => by rw [(key j hj).2.2]] at h7
    linarith

/-- The two ends of a bin are knots, and it is the only bin between them. -/
theorem bin_knots {e : ℝ × ℝ} (h : FreePartition P) (he : e ∈ P) :
    OracleCount.IsKnot P e.1 ∧ OracleCount.IsKnot P e.2 ∧ insideBins P e.1 e.2 = {e} := by
  have hp := (h.proper e he).2.1
  refine ⟨fun e' he' hlt => ?_, fun e' he' hlt => ?_, ?_⟩
  · rcases h.sep _ he' _ he with h' | h' | h'
    · rw [h'] at hlt; exact (lt_irrefl _ hlt).elim
    · exact h'
    · exact (hlt.not_ge (hp.le.trans h')).elim
  · rcases h.sep _ he' _ he with h' | h' | h'
    · rw [h']
    · exact h'.trans hp.le
    · exact (hlt.not_ge h').elim
  · ext e'
    simp only [insideBins, Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨h1, h2, h3⟩
      have := (h.proper e' h1).2.1
      rcases h.sep _ h1 _ he with h' | h' | h'
      · exact h'
      · linarith
      · linarith
    · rintro rfl; exact ⟨he, le_rfl, le_rfl⟩

/-- A split of one bin as a replacement. -/
theorem split_patch {x : ℝ} (hlx : l < x) (hxr : x < r) :
    Patch (fun _ => True) l r ({(l,x)} ∪ {(x,r)}) ∧
      lossOf f X ({(l,x)} ∪ {(x,r)}) = binLossOf f X l x + binLossOf f X x r := by
  have h1 := Patch.singleton (allowed := fun _ => True) hlx trivial trivial
  have h2 := Patch.singleton (allowed := fun _ => True) hxr trivial trivial
  refine ⟨h1.append h2 hlx.le hxr.le, ?_⟩
  rw [h1.lossOf_append h2]; simp [lossOf]

end OracleCount.SharpCount
