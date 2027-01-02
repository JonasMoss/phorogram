module
public import Penalised.FastFlankSide
import Mathlib.Tactic

/-! Splitting at an arbitrary pair of real points omits at most two straddling bins. See oracle/notes/response-tubes.md, Total count comparison. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.FlankSplit
open Real Set PressureGrid PressureGaussian SurvivalMenu SurvivalWindow SurvivalConfidence LongResponse.Interlace RigidityHeight RigidityWinner FlankLocal FlankCount
open scoped Classical

variable {m : ℕ} {G : Grid m} {a b x l r : ℝ} {D : Bins}

def through (D : Bins) (x : ℝ) := D.filter fun e => e.1 < x ∧ x < e.2

theorem one (hd : legal G D) (x : ℝ) : (through D x).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun e he f hf => ?_
  obtain ⟨he,ha,hb⟩ := Finset.mem_filter.mp he
  obtain ⟨hf,hc,hd'⟩ := Finset.mem_filter.mp hf
  exact (hd.1.sep _ he _ hf).resolve_right fun h =>
    h.elim (fun h' => hb.not_ge (h'.trans hc.le)) (fun h' => hd'.not_ge (h'.trans ha.le))

theorem bracket (hd : legal G D) (hl : 0 ≤ x) (hr : x ≤ m*G.step) :
    ∃ u v, 0 ≤ u ∧ u ≤ x ∧ x ≤ v ∧ v ≤ m*G.step ∧ v-u ≤ 2 ∧ IsKnot D u ∧ IsKnot D v := by
  by_cases h : IsKnot D x
  · exact ⟨x,x,hl,le_rfl,le_rfl,hr,by linarith,h,h⟩
  unfold IsKnot at h
  push Not at h
  obtain ⟨e,he,h₁,h₂⟩ := h
  exact ⟨e.1,e.2,(hd.1.proper _ he).1,h₁.le,h₂.le,(hd.1.proper _ he).2.2,
    (hd.2 _ he).2,RigidityShift.endpoints hd he⟩

theorem split_at (hd : legal G D) (hx : l ≤ x) (hy : x ≤ r) :
    (insideBins D l x).card + (insideBins D x r).card ≤ (insideBins D l r).card ∧
    (insideBins D l r).card ≤ (insideBins D l x).card + (insideBins D x r).card + 1 := by
  have hj : Disjoint (insideBins D l x) (insideBins D x r) := by
    refine Finset.disjoint_left.mpr fun e he hf => ?_
    obtain ⟨h,_,h₁⟩ := Finset.mem_filter.mp he
    exact (hd.1.proper _ h).2.1.not_ge (h₁.trans (Finset.mem_filter.mp hf).2.1)
  have hs : insideBins D l r ⊆ (insideBins D l x ∪ insideBins D x r) ∪ through D x := by
    intro e he
    obtain ⟨h,h₁,h₂⟩ := Finset.mem_filter.mp he
    rcases le_or_gt e.2 x with h'|h'
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨h,h₁,h'⟩))
    rcases le_or_gt x e.1 with h''|h''
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨h,h'',h₂⟩))
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨h,h'',h'⟩)
  rw [← Finset.card_union_of_disjoint hj]
  exact ⟨Finset.card_le_card (Finset.union_subset (inc _ le_rfl hy) (inc _ hx le_rfl)),
    (Finset.card_le_card hs).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_left (one hd x) _))⟩

theorem total (hd : legal G D) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ m*G.step) :
    pre D a + (insideBins D a b).card + post D (m*G.step) b ≤ D.card ∧
    D.card ≤ pre D a + (insideBins D a b).card + post D (m*G.step) b + 2 := by
  have h := split_at hd (ha.trans hab) hb
  have h' := split_at hd ha hab
  have he : insideBins D 0 (m*G.step) = D := by
    exact Finset.filter_true_of_mem (fun e he =>
      ⟨(hd.1.proper _ he).1,(hd.1.proper _ he).2.2⟩)
  rw [he] at h
  unfold pre post
  omega

end OracleCount.Penalised.Extreme.Fast.FlankSplit
