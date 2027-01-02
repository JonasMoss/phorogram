module
public import Penalised.FastRigidityLeaf
import Mathlib.Tactic

/-! Cutting a contiguous patch after a prescribed number of bins. The pieces remain ordinary finite sets of pairs. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.RigiditySplit
open Real MeasureTheory Set Filter Topology ProbabilityTheory PressureGrid SurvivalGrid SurvivalWindow SurvivalFeasible
open scoped Classical

variable {m i : ℕ} {G : Grid m} {D B E : Bins} {x y : ℝ}

theorem span (hd : piece G x y D) (hc : 0 < D.card) : x < y := by
  obtain ⟨e,he⟩ := Finset.card_pos.mp hc
  obtain ⟨h₁,h₂,h₃⟩ := hd.1.proper _ he
  exact h₁.trans_lt (h₂.trans_le h₃)

theorem endpoints (hd : piece G x y D) (hc : 0 < D.card) :
    SurvivalConfidence.vertex G x ∧ SurvivalConfidence.vertex G y := by
  have h := span hd hc
  obtain ⟨u,hu,_,_,_⟩ := ShapePatch.peel hd.1 h
  obtain ⟨v,hv,hm⟩ := Finset.exists_max_image D Prod.snd (Finset.card_pos.mp hc)
  have he : v.2 = y := by
    refine (hd.1.proper _ hv).2.2.eq_or_lt.resolve_right fun h' => ?_
    obtain ⟨d,hd',he⟩ := hd.1.covers v.2 ⟨(hd.1.proper _ hv).1.trans
      (hd.1.proper _ hv).2.1.le,h'⟩
    exact he.2.not_ge (hm d hd')
  exact ⟨(hd.1.knots _ hu).1, he ▸ (hd.1.knots _ hv).2⟩

theorem single (hd : piece G x y D) (hc : D.card = 1) : D = {(x,y)} := by
  obtain ⟨b,hb,_,hl,hF⟩ := ShapePatch.peel hd.1 (span hd (by omega))
  have he : D.erase (x,b) = ∅ := Finset.card_eq_zero.mp (by rw [Finset.card_erase_of_mem hb,hc])
  have hy : b = y := by
    refine hl.eq_or_lt.resolve_right fun h => ?_
    obtain ⟨e,he',_⟩ := hF.covers b ⟨le_rfl,h⟩
    simp [he] at he'
  rw [← Finset.insert_erase hb,he,hy]
  rfl

theorem cut (hd : piece G x y D) (hi : i < D.card) :
    ∃ u B E, D = B ∪ E ∧ Disjoint B E ∧ piece G x u B ∧ piece G u y E ∧ B.card = i ∧ x ≤ u := by
  induction i generalizing x D with
  | zero =>
    refine ⟨x,∅,D,by simp,by simp,⟨⟨by simp,by simp,by simp,by simp⟩,by simp⟩,hd,rfl,le_rfl⟩
  | succ i ih =>
    obtain ⟨b,hb,hx,_,hF⟩ := ShapePatch.peel hd.1 (span hd (by omega))
    have hs : piece G b y (D.erase (x,b)) := ⟨hF,fun e he => hd.2 e (Finset.mem_of_mem_erase he)⟩
    obtain ⟨u,B,E,hD,hdis,hB,hE,hc,hu⟩ := ih hs (by rw [Finset.card_erase_of_mem hb]; omega)
    have h₁ := Patch.singleton hx (hd.1.knots _ hb).1 (hd.1.knots _ hb).2
    have hp := h₁.append hB.1 hx.le hu
    refine ⟨u,{(x,b)} ∪ B,E,?_,hp.disjoint hE.1,⟨hp,?_⟩,hE,?_,hx.le.trans hu⟩
    · rw [Finset.union_assoc,← hD,Finset.singleton_union,Finset.insert_erase hb]
    · intro e he
      rcases Finset.mem_union.mp he with h|h
      · obtain rfl := Finset.mem_singleton.mp h
        exact hd.2 _ hb
      exact hB.2 _ h
    rw [Finset.card_union_of_disjoint (h₁.disjoint hB.1),Finset.card_singleton,hc,add_comm]

end OracleCount.Penalised.Extreme.Fast.RigiditySplit
