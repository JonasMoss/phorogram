module
public import Penalised.FastFlankSwap
import Mathlib.Tactic

/-! Counting on a shared side by stripping one bin at a time. At a common knot the two least counts agree. See oracle/notes/response-tubes.md, Total count comparison. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.FlankCount
open Real Set PressureGrid PressureGaussian SurvivalMenu SurvivalWindow SurvivalConfidence LongResponse.Interlace RigidityHeight RigidityWinner FlankLocal
open scoped Classical

variable {m : ℕ} {G : Grid m} {z w : Vec m} {a b c d x y H : ℝ} {D : Bins}

def pre (D : Bins) (x : ℝ) := (insideBins D 0 x).card
def post (D : Bins) (H x : ℝ) := (insideBins D x H).card

theorem inc (D : Bins) {a b c d : ℝ} (hl : a ≤ c) (hr : d ≤ b) :
    insideBins D c d ⊆ insideBins D a b := by
  intro e he
  obtain ⟨hh,hu,hv⟩ := Finset.mem_filter.mp he
  exact Finset.mem_filter.mpr ⟨hh,hl.trans hu,hv.trans hr⟩

theorem pre_mono (D : Bins) (h : x ≤ y) : pre D x ≤ pre D y :=
  Finset.card_le_card (inc D le_rfl h)

theorem post_anti (D : Bins) (H : ℝ) (h : x ≤ y) : post D H y ≤ post D H x :=
  Finset.card_le_card (inc D h le_rfl)

theorem pre_step (hd : legal G D) (hn : 0 < pre D x) :
    ∃ c d, (c,d) ∈ D ∧ d ≤ x ∧ pre D x = pre D d ∧ pre D x = pre D c + 1 := by
  obtain ⟨⟨c,d⟩,he,hm⟩ := Finset.exists_max_image (insideBins D 0 x) Prod.snd
    (Finset.card_pos.mp hn)
  obtain ⟨h,hl,hr⟩ := Finset.mem_filter.mp he
  have hcd : c < d := (hd.1.proper _ h).2.1
  refine ⟨c,d,h,hr,le_antisymm (Finset.card_le_card ?_) (pre_mono D hr),?_⟩
  · intro e he'
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp he').1,
      (Finset.mem_filter.mp he').2.1,hm _ he'⟩
  have heq : insideBins D 0 x = insert (c,d) (insideBins D 0 c) := by
    refine Finset.Subset.antisymm ?_ (Finset.insert_subset he (inc _ le_rfl (hcd.le.trans hr)))
    intro e he'
    obtain ⟨hv,hv',_⟩ := Finset.mem_filter.mp he'
    rcases hd.1.sep _ hv _ h with h'|h'|h'
    · exact Finset.mem_insert.mpr (Or.inl h')
    · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hv,hv',h'⟩)
    exact ((h'.trans_lt (hd.1.proper _ hv).2.1).not_ge (hm e he')).elim
  unfold pre
  rw [heq,Finset.card_insert_of_notMem (by simp [insideBins,hcd.not_ge])]

theorem post_step (hd : legal G D) (hn : 0 < post D (m*G.step) x) :
    ∃ c d, (c,d) ∈ D ∧ x ≤ c ∧ post D (m*G.step) x = post D (m*G.step) c ∧
      post D (m*G.step) x = post D (m*G.step) d + 1 := by
  obtain ⟨⟨c,d⟩,he,hm⟩ := Finset.exists_min_image (insideBins D x (m*G.step)) Prod.fst
    (Finset.card_pos.mp hn)
  obtain ⟨h,hl,hr⟩ := Finset.mem_filter.mp he
  have hcd : c < d := (hd.1.proper _ h).2.1
  refine ⟨c,d,h,hl,le_antisymm (Finset.card_le_card ?_) (post_anti D _ hl),?_⟩
  · intro e he'
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp he').1,hm _ he',
      (Finset.mem_filter.mp he').2.2⟩
  have heq : insideBins D x (m*G.step) = insert (c,d) (insideBins D d (m*G.step)) := by
    refine Finset.Subset.antisymm ?_ (Finset.insert_subset he (inc _ (hl.trans hcd.le) le_rfl))
    intro e he'
    obtain ⟨hv,_,hv'⟩ := Finset.mem_filter.mp he'
    rcases hd.1.sep _ hv _ h with h'|h'|h'
    · exact Finset.mem_insert.mpr (Or.inl h')
    · exact (((hd.1.proper _ hv).2.1.trans_le h').not_ge (hm e he')).elim
    exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hv,h',hv'⟩)
  unfold post
  rw [heq,Finset.card_insert_of_notMem (by simp [insideBins,hcd.not_ge])]

theorem counts (f g : ℝ → ℕ) (P : ℝ → Prop)
    (h : ∀ x, P x → 0 < f x → ∃ y, P y ∧ f x = f y + 1 ∧ (f x ≤ g x + 1 ∨ g y < g x))
    (hx : P x) : f x ≤ g x + 1 := by
  suffices ∀ n : ℕ, ∀ u, P u → f u ≤ n → f u ≤ g u + 1 from this (f x) x hx le_rfl
  intro n
  induction n with
  | zero => intros; omega
  | succ n ih =>
    intro u hu hn
    by_cases h' : 0 < f u
    · obtain ⟨v,hv,he,hh⟩ := h u hu h'
      have := ih v hv (by omega)
      omega
    omega

end OracleCount.Penalised.Extreme.Fast.FlankCount
