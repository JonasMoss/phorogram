module
public import WidthPower.InsertMany
public import Penalised.EdgeBias
import Mathlib.Tactic

/-! Exchange of the bins of two partitions between two common cuts. -/
noncomputable section
@[expose] public section
namespace OracleCount.WidthPower
open Real Set Filter Topology MeasureTheory Penalised

variable {n : ℕ} {X : Fin n → ℝ} {A D E : Bins} {w s t : ℝ}

theorem inside_cuts (hz : HasCuts {s,t} D) {e} (he : e ∈ D) (ha : s < e.2) (hb : e.1 < t) :
    e ∈ children D (s,t) :=
  Finset.mem_filter.mpr ⟨he,(hz s (by simp) e he).resolve_left ha.not_ge,
    (hz t (by simp) e he).resolve_right hb.not_ge⟩

theorem swap (hd : Valid w D) (hz : HasCuts {s,t} D) (hc : Valid w E) (hz' : HasCuts {s,t} E) :
    ∃ A, Valid w A ∧ (∀ F : ℝ × ℝ → ℝ, (∑ e ∈ A, F e) =
      (∑ e ∈ D, F e) - (∑ e ∈ children D (s,t), F e) + ∑ e ∈ children E (s,t), F e) ∧
      ∀ {n : ℕ} (X : Fin n → ℝ), ∀ x ∈ Ico s t, histogram X A x = histogram X E x := by
  classical
  let R := D \ children D (s,t)
  have hR : R ⊆ D := Finset.sdiff_subset
  have hC : children E (s,t) ⊆ E := Finset.filter_subset _ _
  have hcross : ∀ e ∈ R, ∀ d ∈ children E (s,t), e.2 ≤ d.1 ∨ d.2 ≤ e.1 := by
    intro e he d hdm
    obtain ⟨_,h₁,h₂⟩ := Finset.mem_filter.mp hdm
    by_contra! h
    exact (Finset.mem_sdiff.mp he).2 (inside_cuts hz (hR he) (h₁.trans_lt h.1) (h.2.trans_le h₂))
  have hdis : Disjoint R (children E (s,t)) := by
    refine Finset.disjoint_left.mpr fun e he hf => ?_
    exact (hd.1.proper e (hR he)).2.1.not_ge ((hcross e he e hf).elim id id)
  have hA : Valid w (R ∪ children E (s,t)) := by
    refine ⟨⟨?_,fun _ _ => ⟨trivial,trivial⟩,?_,?_⟩,?_⟩
    · intro e he
      exact (Finset.mem_union.mp he).elim (fun h => hd.1.proper e (hR h))
        (fun h => hc.1.proper e (hC h))
    · intro e he d hdm
      rcases Finset.mem_union.mp he with he|he <;> rcases Finset.mem_union.mp hdm with hdm|hdm
      · exact hd.1.sep e (hR he) d (hR hdm)
      · exact Or.inr (hcross e he d hdm)
      · exact Or.inr (hcross d hdm e he).symm
      · exact hc.1.sep e (hC he) d (hC hdm)
    · intro x hx
      by_cases h : x ∈ Ico s t
      · obtain ⟨e,he,hte⟩ := hc.1.covers x hx
        exact ⟨e,Finset.mem_union_right _
          (inside_cuts hz' he (h.1.trans_lt hte.2) (hte.1.trans_lt h.2)),hte⟩
      obtain ⟨e,he,hte⟩ := hd.1.covers x hx
      refine ⟨e,Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨he,fun hi => ?_⟩),hte⟩
      obtain ⟨_,h₁,h₂⟩ := Finset.mem_filter.mp hi
      exact h ⟨h₁.trans hte.1,hte.2.trans_le h₂⟩
    · intro e he
      exact (Finset.mem_union.mp he).elim (fun h => hd.2 e (hR h)) (fun h => hc.2 e (hC h))
  refine ⟨_,hA,fun F => ?_,fun X x hx => ?_⟩
  · have hI : children D (s,t) ⊆ D := Finset.filter_subset _ _
    rw [Finset.sum_union hdis, Finset.sum_sdiff_eq_sub hI]
  · by_cases h01 : x ∈ Ico (0:ℝ) 1
    · obtain ⟨e,he,hte⟩ := hc.1.covers x h01
      have hm := inside_cuts hz' he (hx.1.trans_lt hte.2) (hte.1.trans_lt hx.2)
      rw [hc.1.histogram_eq X he hte,hA.1.histogram_eq X (Finset.mem_union_right _ hm) hte]
    · have h0 {B : Bins} (hB : FreePartition B) : histogram X B x = 0 := by
        unfold histogram
        refine Finset.sum_eq_zero fun e he => indicator_of_notMem (fun hxe => h01 ?_) _
        obtain ⟨h1,-,h2⟩ := hB.proper e he
        exact ⟨h1.trans hxe.1,hxe.2.trans_le h2⟩
      rw [h0 hA.1,h0 hc.1]

/-- An additive quantity over the bins between two cuts. -/
theorem telescope (hD : FreePartition D) (hz : HasCuts {s,t} D) (h0 : 0 ≤ s) (hst : s < t)
    (h1 : t ≤ 1) (H : ℝ → ℝ) : ∑ e ∈ children D (s,t), (H e.2-H e.1) = H t-H s := by
  classical
  have key : ∀ N : ℕ, ∀ s, 0 ≤ s → s < t → HasCuts {s,t} D → (children D (s,t)).card = N →
      ∑ e ∈ children D (s,t), (H e.2-H e.1) = H t-H s := by
    intro N
    induction N using Nat.strongRecOn with
    | _ N ih =>
      intro s h0 hst hz hN
      obtain ⟨e,he,hse⟩ := hD.covers s ⟨h0,hst.trans_le h1⟩
      have hm := inside_cuts hz he hse.2 (hse.1.trans_lt hst)
      obtain ⟨-,h2,h3⟩ := Finset.mem_filter.mp hm
      have hes : e.1 = s := le_antisymm hse.1 h2
      have hlt := (hD.proper e he).2.1
      have hsplit : children D (s,t) = insert e (children D (e.2,t)) := by
        ext d
        rw [Finset.mem_insert]
        constructor
        · intro hd
          obtain ⟨hd',h4,h5⟩ := Finset.mem_filter.mp hd
          rcases hD.sep d hd' e he with h|h|h
          · exact .inl h
          · linarith [(hD.proper d hd').2.1]
          · exact .inr (Finset.mem_filter.mpr ⟨hd',h,h5⟩)
        · rintro (rfl|hd)
          · exact hm
          · obtain ⟨hd',h4,h5⟩ := Finset.mem_filter.mp hd
            exact Finset.mem_filter.mpr ⟨hd',by linarith,h5⟩
      have hnot : e ∉ children D (e.2,t) := fun h => by
        linarith [(Finset.mem_filter.mp h).2.1]
      rw [hsplit,Finset.sum_insert hnot]
      rcases h3.eq_or_lt with h3|h3
      · have : children D (e.2,t) = ∅ := by
          refine Finset.eq_empty_iff_forall_notMem.mpr fun d hd => ?_
          obtain ⟨hd',h4,h5⟩ := Finset.mem_filter.mp hd
          linarith [(hD.proper d hd').2.1]
        rw [this,Finset.sum_empty,add_zero,h3,hes]
      · have hz2 : HasCuts {e.2,t} D := by
          intro z hzm d hd
          rcases Finset.mem_insert.mp hzm with rfl|h
          · rcases hD.sep d hd e he with h|h|h
            · left; rw [h]
            · left; linarith
            · exact .inr h
          · exact hz z (by simp [Finset.mem_singleton.mp h]) d hd
        have hc : (children D (e.2,t)).card < N := by
          rw [← hN,hsplit,Finset.card_insert_of_notMem hnot]; omega
        have h01 : 0 ≤ e.2 := (hD.proper e he).1.trans hlt.le
        rw [ih _ hc e.2 h01 h3 hz2 rfl,hes]
        ring
  exact key _ s h0 hst hz rfl

end OracleCount.WidthPower
