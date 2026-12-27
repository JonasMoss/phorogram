module
public import Penalised.FastFlankLocal
import Mathlib.Tactic

/-! The full menu admits both supporting moves needed for strict uncrossing, even next to a horizon endpoint. See oracle/notes/response-tubes.md, Total count comparison. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.FlankGain
open Real Set PressureGrid PressureGaussian SurvivalMenu SurvivalWindow SurvivalConfidence LongResponse.Interlace RigidityHeight RigidityWinner FlankLocal RefreshCut
open scoped Classical

variable {m : ℕ} {G : Grid m} {D : Bins} {z : Vec m} {a b c d l r u p : ℝ}

theorem following (hd : legal G D) (hu : IsKnot D u) (hl : 0 ≤ u) (hr : u < m*G.step) :
    ∃ v, (u,v) ∈ D := by
  obtain ⟨⟨w,v⟩,he,hw,hv⟩ := hd.1.covers _ ⟨hl,hr⟩
  have heq : w = u := hw.eq_or_lt.resolve_right fun h => hv.not_ge (hu _ he h)
  exact ⟨v,heq ▸ he⟩

theorem previous (hd : legal G D) (hu : IsKnot D u) (hl : 0 < u) (hr : u ≤ m*G.step) :
    ∃ v, (v,u) ∈ D := by
  have h := (RigidityPhase.cut_piece hd le_rfl hr (start hd) hu).1
  obtain ⟨e,he,_⟩ := h.covers 0 ⟨le_rfl,hl⟩
  obtain ⟨v,hv,hm⟩ := Finset.exists_max_image _ Prod.snd ⟨e,he⟩
  have heq : v.2 = u := by
    obtain ⟨h₁,h₂,h₃⟩ := h.proper _ hv
    refine h₃.eq_or_lt.resolve_right fun h' => ?_
    obtain ⟨f,hf,_,hf'⟩ := h.covers v.2 ⟨h₁.trans h₂.le,h'⟩
    exact hf'.not_ge (hm f hf)
  exact ⟨v.1,by rw [← heq]; exact (Finset.mem_filter.mp hv).1⟩

theorem increasing (h : Qualified G z p) (hl : (l,c) ∈ select G z) (hr : (c,r) ∈ select G z) :
    chord (path G z) l c < chord (path G z) c r := by
  have hj := (RigidityHeight.jumps h.widths h.heights hl hr rfl).1
  exact sub_pos.mp (lt_of_lt_of_le zero_lt_one hj)

theorem line (hg : Full G) (h : Qualified G z p)
    (hl : (l,c) ∈ select G z) (hr : (c,r) ∈ select G z)
    (hu : vertex G u) (hd : |u-c| ≤ 1/4) :
    (chord (path G z) l c + chord (path G z) c r)*(u-c)/2 ≤ path G z u - path G z c := by
  have hs : SurvivalFeasible.regular (select G z) := by
    intro e he
    obtain ⟨h₁,h₂⟩ := h.widths _ he
    constructor <;> linarith
  exact (SurvivalFeasible.move hg hs hl hr (SurvivalFeasible.align hu) hd).line (increasing h hl hr)

theorem strict (hg : Full G) (h : Qualified G z p) (he : (c,d) ∈ select G z)
    (ha : vertex G a) (hb : vertex G b) (h₀ : 0 ≤ a) (hH : b ≤ m*G.step)
    (hac : a < c) (hdb : d < b) (hw : b-a ≤ 21/20) :
    edge (path G z) a b + edge (path G z) c d <
      edge (path G z) a d + edge (path G z) c b := by
  have hv := FlankLocal.valid hg z
  have hs : 19/20 ≤ d-c := (h.widths _ he).1
  have hcd : c < d := by linarith
  obtain ⟨hc,hd⟩ := RigidityShift.endpoints hv he
  obtain ⟨l,hl⟩ := previous hv hc (h₀.trans_lt hac) (by change c ≤ _; linarith)
  obtain ⟨r,hr⟩ := following hv hd (by change 0 ≤ d; linarith) (hdb.trans_le hH)
  exact gain_of_support hac hcd hdb (increasing h hl he) (increasing h he hr)
    (div_mul_cancel₀ _ (sub_pos.mpr hcd).ne').symm
    (line hg h hl he ha (abs_le.mpr ⟨by linarith,by linarith⟩))
    (line hg h he hr hb (abs_le.mpr ⟨by linarith,by linarith⟩))

end OracleCount.Penalised.Extreme.Fast.FlankGain
