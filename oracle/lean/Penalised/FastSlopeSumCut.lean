module
public import Penalised.FastSlopeSumCriterion
import Mathlib.Tactic

/-! Move to a nearby admissible cut by a single split. No old knot is removed. See oracle/notes/response-profile.md, Empirical slope blocks. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SlopeSumCut
open Real Set MeasureTheory Filter Topology ShapeReplace ScanSampleRate MarkedPieces
open scoped Classical

variable {n : ℕ} {f g : ℝ → ℝ} {Y : Fin n → ℝ} {B C D S : Bins}
  {a b u w h L p m U l r x y z α K M T R : ℝ}
  {F H : (ℝ × ℝ) → ℝ} {G : Finset ℝ}
  {N : ℕ → ℕ} {V W A : ℕ → ℝ}

def Splits (w K : ℝ) (F : (ℝ × ℝ) → ℝ) :=
  ∀ a z b : ℝ, 0 ≤ a → b ≤ 1 → w ≤ z-a → w ≤ b-z →
    F (a,b) ≤ F (a,z) + F (z,b) + K

def Refine (w K : ℝ) (F : (ℝ × ℝ) → ℝ) (B : Bins) (x : ℝ) :=
  ∃ C, Valid w C ∧ IsKnot C x ∧ (∀ y, IsKnot B y → IsKnot C y) ∧
    (∑ e ∈ B, F e) ≤ (∑ e ∈ C, F e) + K

theorem unchanged (hb : Valid w B) (hk : IsKnot B x) (hK : 0 ≤ K) (F : ℝ × ℝ → ℝ) :
    Refine w K F B x :=
  ⟨B,hb,hk,fun _ h => h,le_add_of_nonneg_right hK⟩

theorem ends (hb : Valid w B) (he : (a,b) ∈ B) : IsKnot B a ∧ IsKnot B b := by
  have ht : a < b := (hb.1.proper _ he).2.1
  have hh (e) (h : e ∈ B) := hb.1.sep _ h _ he
  constructor
  · intro e h hl
    rcases hh e h with rfl|ha|ha
    · exact (lt_irrefl _ hl).elim
    · exact ha
    · exact (ht.not_ge (ha.trans hl.le)).elim
  intro e h hl
  rcases hh e h with rfl|ha|ha
  · exact le_rfl
  · exact ha.trans ht.le
  · exact (hl.not_ge ha).elim

theorem divide (hb : Valid w B) (hw : 0 < w) (hs : Splits w K F)
    (he : (a,b) ∈ B) (hl : w ≤ x-a) (hr : w ≤ b-x) : Refine w K F B x := by
  obtain ⟨ha,ht,hb'⟩ := hb.1.proper _ he
  have h₁ := Feasible.singleton hw hl
  have h₂ := Feasible.singleton hw hr
  have h₃ := h₁.append h₂ (by linarith) (by linarith)
  have hsub := Finset.singleton_subset_iff.mpr he
  have h₄ : Piece a b {(a,b)} := Patch.singleton ht trivial trivial
  have h₅ := replace_valid hb hsub h₄ h₃
  refine ⟨_,h₅,(ends h₅ (Finset.mem_union_right _
    (Finset.mem_union_left _ (Finset.mem_singleton_self (a,x))))).2,?_,?_⟩
  · intro y hy e hm ho
    rcases Finset.mem_union.mp hm with h|h
    · exact hy _ (Finset.mem_sdiff.mp h).1 ho
    rcases Finset.mem_union.mp h with h|h
    · obtain rfl := Finset.mem_singleton.mp h
      exact (show x ≤ b by linarith).trans (hy _ he ho)
    obtain rfl := Finset.mem_singleton.mp h
    exact hy (a,b) he (show a < y from (sub_pos.mp (hw.trans_le hl)).trans ho)
  have hm := sum_change hb hsub h₄ h₃.1 F
  rw [Finset.sum_union (h₁.1.disjoint h₂.1),Finset.sum_singleton,Finset.sum_singleton,
    Finset.sum_singleton] at hm
  linarith only [hm,hs a x b ha hb' hl hr]


theorem nearby (hb : Valid w B) (hw : 0 < w) (hK : 0 ≤ K) (hs : Splits w K F)
    (ht : z ∈ Ico (0:ℝ) 1) : ∃ x ∈ Icc (z-w) (z+w), Refine w K F B x := by
  obtain ⟨⟨a,b⟩,he,h₁,h₂⟩ := hb.1.covers z ht
  change a ≤ z at h₁
  change z < b at h₂
  by_cases hl : w ≤ z-a
  · by_cases hr : w ≤ b-z
    · exact ⟨z,⟨by linarith,by linarith⟩,divide hb hw hs he hl hr⟩
    exact ⟨b,⟨by linarith,by linarith⟩,unchanged hb (ends hb he).2 hK F⟩
  exact ⟨a,⟨by linarith,by linarith⟩,unchanged hb (ends hb he).1 hK F⟩

theorem bracket (hb : Valid w B) (hw : 0 < w) (hK : 0 ≤ K) (hs : Splits w K F)
    (hx : 3*w ≤ x) (hy : x+3*w ≤ 1) :
    ∃ C a b, Valid w C ∧ a ∈ Icc (x-3*w) (x-w) ∧ b ∈ Icc (x+w) (x+3*w) ∧
      IsKnot C a ∧ IsKnot C b ∧ (∀ y, IsKnot B y → IsKnot C y) ∧
      (∑ e ∈ B, F e) ≤ (∑ e ∈ C, F e) + 2*K := by
  obtain ⟨a,⟨ha,ha'⟩,D,hD,ka,h₁,h₂⟩ := nearby hb hw hK hs
    (z := x-2*w) ⟨by linarith,by linarith⟩
  obtain ⟨b,⟨hb,hb'⟩,C,hC,kb,h₃,h₄⟩ := nearby hD hw hK hs
    (z := x+2*w) ⟨by linarith,by linarith⟩
  exact ⟨C,a,b,hC,⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,
    h₃ _ ka,kb,fun y h => h₃ y (h₁ y h),by linarith⟩

end OracleCount.Penalised.Extreme.Fast.SlopeSumCut
