module
public import Penalised.FastSurvivalFeasible
import Mathlib.Tactic

/-! Localize a full-menu optimum to a fixed length window containing any given bin, including at the two horizon endpoints. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SurvivalWindow
open Real MeasureTheory Set Filter Topology ProbabilityTheory OracleCount.Penalised.Local PressureGrid PressureGaussian SurvivalMenu SurvivalConfidence
open scoped Classical

variable {m : ℕ} {G : Grid m} {D B E : Bins} {l r : ℝ}

def piece (G : Grid m) (l r : ℝ) (D : Bins) :=
  Patch (vertex G) l r D ∧ ∀ e ∈ D, e.2-e.1 ∈ Icc (1/2:ℝ) 2

theorem window (hd : legal G D) {e : ℝ × ℝ} (he : e ∈ D) (hH : 2050 ≤ m*G.step) :
    ∃ u ∈ D, ∃ v ∈ D, u.1 ≤ e.1 ∧ e.2 ≤ v.2 ∧ v.2-u.1 ∈ Icc (1024:ℝ) 1026 := by
  have h := hd.1.proper _ he
  have h' := (hd.2 _ he).2
  by_cases hx : e.1+1024 < m*G.step
  · obtain ⟨v,hv,hs⟩ := hd.1.covers _ ⟨by linarith [h.1],hx⟩
    refine ⟨e,he,v,hv,le_rfl,by linarith [hs.2],?_,?_⟩ <;> linarith [hs.1,hs.2,(hd.2 _ hv).2]
  obtain ⟨u,hu,hs⟩ := hd.1.covers (e.2-1024) ⟨by linarith [h.2.1],by linarith [h.2.2]⟩
  refine ⟨u,hu,e,he,by linarith [hs.1],le_rfl,?_,?_⟩ <;> linarith [hs.1,hs.2,(hd.2 _ hu).2]

theorem restrict (hd : legal G D) {u v : ℝ × ℝ} (hu : u ∈ D) (hv : v ∈ D) :
    piece G u.1 v.2 (insideBins D u.1 v.2) := by
  refine ⟨⟨?_,fun e he => hd.1.knots _ (Finset.mem_filter.mp he).1,
    fun e he f hf => hd.1.sep _ (Finset.mem_filter.mp he).1 _ (Finset.mem_filter.mp hf).1,?_⟩,
    fun e he => hd.2 _ (Finset.mem_filter.mp he).1⟩
  · intro e he
    obtain ⟨h,h₁,h₂⟩ := Finset.mem_filter.mp he
    exact ⟨h₁,(hd.1.proper e h).2.1,h₂⟩
  intro t ht
  obtain ⟨e,he,h⟩ := hd.1.covers t ⟨(hd.1.proper _ hu).1.trans ht.1,
    ht.2.trans_le (hd.1.proper _ hv).2.2⟩
  refine ⟨e,Finset.mem_filter.mpr ⟨he,?_,?_⟩,h⟩
  · rcases hd.1.sep e he u hu with rfl|ha|ha
    · exact le_rfl
    · exact (h.2.not_ge (ha.trans ht.1)).elim
    exact (hd.1.proper _ hu).2.1.le.trans ha
  rcases hd.1.sep e he v hv with rfl|ha|ha
  · exact le_rfl
  · exact ha.trans (hd.1.proper _ hv).2.1.le
  exact (ht.2.not_ge (ha.trans h.1)).elim

theorem swap (hd : legal G D) (hb : piece G l r B) (he : piece G l r E) (hs : B ⊆ D)
    (hl : 0 ≤ l) (hr : r ≤ m*G.step) :
    legal G ((D \ B) ∪ E) ∧ Disjoint (D \ B) E := by
  have old {e} (h : e ∈ D \ B) := (Finset.mem_sdiff.mp h).1
  have cross {e f} (h : e ∈ D \ B) (hf : f ∈ E) : e.2 ≤ f.1 ∨ f.2 ≤ e.1 := by
    obtain ⟨ha,hf',hc⟩ := he.1.proper _ hf
    by_contra! h'
    obtain ⟨d,hd',ht⟩ := hb.1.covers (max e.1 f.1)
      ⟨ha.trans (le_max_right ..),(max_lt h'.2 hf').trans_le hc⟩
    rcases hd.1.sep e (old h) d (hs hd') with rfl|h₁|h₁
    · exact (Finset.mem_sdiff.mp h).2 hd'
    · exact (max_lt (hd.1.proper _ (old h)).2.1 h'.1).not_ge (h₁.trans ht.1)
    exact ht.2.not_ge (h₁.trans (le_max_left ..))
  refine ⟨⟨⟨?_,?_,?_,?_⟩,?_⟩,Finset.disjoint_left.mpr fun _ ha hf =>
    (he.1.proper _ hf).2.1.not_ge ((cross ha hf).elim id id)⟩
  · intro e h
    rcases Finset.mem_union.mp h with h|h
    · exact hd.1.proper _ (old h)
    obtain ⟨ha,hb,hc⟩ := he.1.proper _ h
    exact ⟨hl.trans ha,hb,hc.trans hr⟩
  · exact fun _ h => (Finset.mem_union.mp h).elim (fun h => hd.1.knots _ (old h)) (he.1.knots _)
  · intro e h f h'
    rcases Finset.mem_union.mp h with h|h <;> rcases Finset.mem_union.mp h' with h'|h'
    · exact hd.1.sep _ (old h) _ (old h')
    · exact Or.inr (cross h h')
    · exact Or.inr (cross h' h).symm
    exact he.1.sep _ h _ h'
  · intro t ht
    by_cases h : t ∈ Ico l r
    · obtain ⟨e,hh,h'⟩ := he.1.covers t h
      exact ⟨e,Finset.mem_union_right _ hh,h'⟩
    obtain ⟨e,hh,h'⟩ := hd.1.covers t ht
    refine ⟨e,Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hh,?_⟩),h'⟩
    intro hn
    obtain ⟨ha,_,hc⟩ := hb.1.proper _ hn
    exact h ⟨ha.trans h'.1,h'.2.trans_le hc⟩
  exact fun _ h => (Finset.mem_union.mp h).elim (fun h => hd.2 _ (old h)) (he.2 _)

theorem local_optimum {z : Vec m} (hg : Full G) (hb : piece G l r B) (he : piece G l r E)
    (hs : B ⊆ select G z) (hl : 0 ≤ l) (hr : r ≤ m*G.step) :
    PressureGrid.gain G z E ≤ PressureGrid.gain G z B := by
  obtain ⟨hv,hn⟩ := swap ((hg _).mp ((winner G).mem z)) hb he hs hl hr
  have ht := (winner G).best z _ ((hg _).mpr hv)
  have hh := Finset.sum_sdiff hs (f := fun e => LongResponse.Interlace.edge (path G z) e.1 e.2)
  unfold PressureGrid.gain at ht ⊢
  rw [Finset.sum_union hn,← hh] at ht
  exact le_of_add_le_add_left ht

end OracleCount.Penalised.Extreme.Fast.SurvivalWindow
