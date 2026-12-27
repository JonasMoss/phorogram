module

public import HaarRisk.KnotFreeBase
import Mathlib.Tactic

/-! # Local changes of feasible partitions

See oracle/notes/knot-stein.md, "Three peaks force a movable cut".
The agreement statement tracks the knots outside the changed interval even
when a split modifies a bin crossing several blocks. -/

noncomputable section
@[expose] public section
namespace OracleCount.Knot.Free
open Set

variable {B D E : Bins} {l r δ L x u v a p : ℝ}

theorem left_knot (h : Piece l r B) {e : ℝ × ℝ} (he : e ∈ B) : IsKnot B e.1 := by
  intro f hf ht
  rcases h.sep f hf e he with h'|h'|h'
  · subst f; exact (lt_irrefl _ ht).elim
  · exact h'
  · exact (h'.not_gt (ht.trans (h.proper e he).2.1)).elim

theorem right_knot (h : Piece l r B) {e : ℝ × ℝ} (he : e ∈ B) : IsKnot B e.2 := by
  intro f hf ht
  rcases h.sep f hf e he with h'|h'|h'
  · subst f; exact le_rfl
  · exact h'.trans (h.proper e he).2.1.le
  · exact (ht.not_ge h').elim

theorem inside (h : Piece 0 L B) (hl : 0 ≤ l) (hr : r ≤ L)
    (hk : IsKnot B l) (hk' : IsKnot B r) : Piece l r (insideBins B l r) := by
  have sub : insideBins B l r ⊆ B := Finset.filter_subset _ _
  refine ⟨?_, fun _ _ => ⟨trivial,trivial⟩,
    fun _ he _ hf => h.sep _ (sub he) _ (sub hf), ?_⟩
  · intro e he
    obtain ⟨he', hl', hr'⟩ := Finset.mem_filter.mp he
    exact ⟨hl', (h.proper _ he').2.1, hr'⟩
  · intro t ht
    obtain ⟨e, he, hte⟩ := h.covers t ⟨hl.trans ht.1, ht.2.trans_le hr⟩
    refine ⟨e, Finset.mem_filter.mpr ⟨he, ?_, hk' e he (hte.1.trans_lt ht.2)⟩, hte⟩
    exact le_of_not_gt fun hlt => hte.2.not_ge ((hk e he hlt).trans ht.1)

/-- A telescoping sum on a finite interval partition. -/
theorem telescope (h : Piece l r D) (hlr : l ≤ r) (f : ℝ → ℝ) :
    (∑ e ∈ D, (f e.2 - f e.1)) = f r - f l := by
  induction D using Finset.strongInductionOn generalizing l with
  | _ D ih =>
    rcases hlr.eq_or_lt with h0|h0
    · have hD : D = ∅ := by
        apply Finset.eq_empty_of_forall_notMem
        intro e he
        obtain ⟨h1,h2,h3⟩ := h.proper _ he
        linarith
      simp [hD,h0]
    obtain ⟨e,he,ht⟩ := h.covers l ⟨le_rfl,h0⟩
    have h1 := (h.proper _ he).1.antisymm ht.1
    have hE : Piece e.2 r (D.erase e) := by
      refine ⟨?_,fun _ _ => ⟨trivial,trivial⟩,
        fun _ hu _ hv => h.sep _ (Finset.mem_of_mem_erase hu) _ (Finset.mem_of_mem_erase hv), ?_⟩
      · intro v hv
        obtain ⟨hne,hv'⟩ := Finset.mem_erase.mp hv
        obtain ⟨hv1,hv2,hv3⟩ := h.proper _ hv'
        refine ⟨?_,hv2,hv3⟩
        rcases h.sep v hv' e he with h'|h'|h'
        · exact (hne h').elim
        · linarith
        · exact h'
      · intro t ht'
        obtain ⟨v,hv,hvt⟩ := h.covers t ⟨ht.2.le.trans ht'.1,ht'.2⟩
        refine ⟨v, Finset.mem_erase.mpr ⟨?_,hv⟩, hvt⟩
        rintro rfl
        exact hvt.2.not_ge ht'.1
    rw [← Finset.add_sum_erase _ _ he, ih _ (Finset.erase_ssubset he) hE (h.proper _ he).2.2, h1]
    ring

theorem score_flat (h : Piece l r D) (hlr : l ≤ r) (Y : ℝ → ℝ) (p a : ℝ) :
    score Y p D = score (flat Y a) p D + (2*a*Y r-a^2*r - (2*a*Y l-a^2*l)) := by
  rw [← telescope h hlr (fun t => 2*a*Y t-a^2*t), score, score, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e he
  have hw := sub_pos.mpr (h.proper _ he).2.1
  unfold energy flat
  field_simp
  ring

theorem outside (hB : Piece 0 L B) (hsub : D ⊆ B) (hD : Piece l r D)
    {e : ℝ × ℝ} (he : e ∈ B \ D) (hlt : l < r) :
    e.2 ≤ l ∨ r ≤ e.1 := by
  obtain ⟨heB,hne⟩ := Finset.mem_sdiff.mp he
  by_cases hr : r ≤ e.1
  · exact Or.inr hr
  left
  by_contra! hl
  obtain ⟨d,hd,ht⟩ := hD.covers (max l e.1)
    ⟨le_max_left ..,max_lt hlt (not_le.mp hr)⟩
  have hh := max_lt hl (hB.proper e heB).2.1
  rcases hB.sep e heB d (hsub hd) with rfl|ha|hb
  · exact hne hd
  · exact hh.not_ge (ha.trans ht.1)
  · exact ht.2.not_ge (hb.trans (le_max_right ..))

theorem change (hB : Valid δ L B) (hsub : D ⊆ B) (hD : Piece l r D)
    (hE : Piece l r E) (hw : ∀ e ∈ E, δ ≤ e.2 - e.1)
    (hl : 0 ≤ l) (hr : r ≤ L) (hlr : l < r) (Y : ℝ → ℝ) (p : ℝ) :
    ∃ C, Valid δ L C ∧ score Y p C - score Y p B = score Y p E - score Y p D ∧
      (∀ t, t ≤ l ∨ r ≤ t → (IsKnot C t ↔ IsKnot B t)) ∧
      (∀ t, l ≤ t → t ≤ r → (IsKnot E t ↔ IsKnot C t)) := by
  let F := B \ D
  have hs : F ⊆ B := Finset.sdiff_subset
  have cross {e f : ℝ × ℝ} (he : e ∈ F) (hf : f ∈ E) : e.2 ≤ f.1 ∨ f.2 ≤ e.1 := by
    obtain ⟨h₁,_,h₃⟩ := hE.proper _ hf
    exact (outside hB.1 hsub hD he hlr).imp (fun h => h.trans h₁) h₃.trans
  have hdis : Disjoint F E :=
    Finset.disjoint_left.mpr fun e he hf =>
      (hE.proper _ hf).2.1.not_ge ((cross he hf).elim id id)
  refine ⟨F ∪ E, ⟨⟨?_,fun _ _ => ⟨trivial,trivial⟩,?_,?_⟩,?_⟩,?_,?_,?_⟩
  · intro e he
    rcases Finset.mem_union.mp he with h|h
    · exact hB.1.proper _ (hs h)
    obtain ⟨h₁,h₂,h₃⟩ := hE.proper _ h
    exact ⟨hl.trans h₁,h₂,h₃.trans hr⟩
  · intro e he f hf
    rcases Finset.mem_union.mp he with he|he <;> rcases Finset.mem_union.mp hf with hf|hf
    · exact hB.1.sep e (hs he) f (hs hf)
    · exact Or.inr (cross he hf)
    · exact Or.inr (cross hf he).symm
    · exact hE.sep _ he _ hf
  · intro t ht
    by_cases h : t ∈ Ico l r
    · obtain ⟨e,he,het⟩ := hE.covers t h
      exact ⟨e,Finset.mem_union_right _ he,het⟩
    obtain ⟨e,he,het⟩ := hB.1.covers t ht
    refine ⟨e,Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨he,?_⟩),het⟩
    intro hd
    obtain ⟨h₁,_,h₂⟩ := hD.proper _ hd
    exact h ⟨h₁.trans het.1,het.2.trans_le h₂⟩
  · intro e he
    exact (Finset.mem_union.mp he).elim (fun h => hB.2 e (hs h)) (hw e)
  · have hsum := Finset.sum_sdiff hsub (f := fun e => energy Y e.1 e.2 - p)
    unfold score F at *
    rw [Finset.sum_union hdis]
    linarith only [hsum]
  · intro t ht
    have simple {G : Bins} (hG : Piece l r G) : IsKnot G t := by
      intro e he het
      obtain ⟨h₁,_,h₂⟩ := hG.proper _ he
      rcases ht with h|h
      · exact (het.not_ge (h.trans h₁)).elim
      · exact h₂.trans h
    constructor
    · intro h e he het
      by_cases he' : e ∈ D
      · exact simple hD _ he' het
      exact h _ (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨he,he'⟩)) het
    · intro h e he het
      exact (Finset.mem_union.mp he).elim (fun h' => h _ (hs h') het)
        (fun h' => simple hE _ h' het)
  · intro t ht ht'
    refine ⟨?_, fun h e he => h e (Finset.mem_union_right _ he)⟩
    intro h e he het
    rcases Finset.mem_union.mp he with h'|h'
    · rcases outside hB.1 hsub hD h' hlr with he'|he'
      · exact he'.trans ht
      · exact (het.not_ge (ht'.trans he')).elim
    · exact h _ h' het

end OracleCount.Knot.Free
