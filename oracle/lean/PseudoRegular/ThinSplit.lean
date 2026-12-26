module

public import PseudoRegular.ThinSet
import Mathlib.Tactic

open Set
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

variable {A D Z : Set ℝ} {B X Y : Bins} {a b s : ℝ} {r : Bool}

/-- A point at which no bin is cut through its interior. -/
def ThinBoundary (B : Bins) (x : ℝ) : Prop :=
  ∀ e ∈ B, e.2 ≤ x ∨ x ≤ e.1

private theorem split_subset {l x t : ℝ} (hl : l < x) (ht : x < t)
    {e : ℝ × ℝ} (he : e ∈ splitBin B l x t) :
    ∃ f ∈ insert (l,t) B, f.1 ≤ e.1 ∧ e.2 ≤ f.2 := by
  simp only [splitBin,Finset.mem_insert,Finset.mem_erase] at he
  rcases he with rfl|rfl|⟨_,he⟩
  · exact ⟨_,Finset.mem_insert_self _ _,le_rfl,ht.le⟩
  · exact ⟨_,Finset.mem_insert_self _ _,hl.le,le_rfl⟩
  exact ⟨e,Finset.mem_insert_of_mem he,le_rfl,le_rfl⟩

theorem ThinCover.split (h : ThinCover Z B) {l x t : ℝ} (he : (l,t) ∈ B)
    (hl : l < x) (ht : x < t) (hx : x ∈ Z) :
    ThinCover Z (splitBin B l x t) := by
  obtain ⟨_,hlz,htz⟩ := h.knots _ he
  have left (e) (ha : e ∈ B.erase (l,t)) : e.2 ≤ l ∨ t ≤ e.1 := by
    obtain ⟨hne,hb⟩ := Finset.mem_erase.mp ha
    exact (h.sep _ hb _ he).resolve_left hne
  constructor
  · intro e ha
    simp only [splitBin,Finset.mem_insert] at ha
    rcases ha with rfl|rfl|ha
    · exact ⟨hl,hlz,hx⟩
    · exact ⟨ht,hx,htz⟩
    exact h.knots _ (Finset.mem_of_mem_erase ha)
  · intro e ha f hb
    simp only [splitBin,Finset.mem_insert] at ha hb
    rcases ha with rfl|rfl|ha <;> rcases hb with rfl|rfl|hb
    all_goals try simp
    all_goals try exact h.sep _ (Finset.mem_of_mem_erase ha) _ (Finset.mem_of_mem_erase hb)
    all_goals first | have := left _ hb | have := left _ ha
    all_goals grind
  · intro a ha b hb y hy hy'
    obtain ⟨e,hm,h1,h2⟩ := h.covers a ha b hb y hy hy'
    by_cases hne : e = (l,t)
    · subst e
      rcases lt_or_ge y x with h3|h3
      · exact ⟨_,Finset.mem_insert_self _ _,h1,h3⟩
      exact ⟨_,Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),h3,h2⟩
    exact ⟨e,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_erase.mpr ⟨hne,hm⟩)),h1,h2⟩

theorem thinCubes_insert_le (B : Bins) {l t : ℝ} (ht : l ≤ t) :
    thinCubes (insert (l,t) B) ≤ (t-l)^3/12 + thinCubes B := by
  by_cases he : (l,t) ∈ B
  · rw [Finset.insert_eq_of_mem he]
    exact le_add_of_nonneg_left (by have := sub_nonneg.mpr ht; positivity)
  rw [thinCubes,Finset.sum_insert he,thinCubes]

theorem thinCubes_split {l x t : ℝ} (he : (l,t) ∈ B) (hl : l < x) (ht : x < t) :
    thinCubes (splitBin B l x t) ≤ thinCubes B := by
  refine (thinCubes_insert_le _ hl.le).trans
    ((add_le_add le_rfl (thinCubes_insert_le _ ht.le)).trans ?_)
  have hs : thinCubes B = (t-l)^3/12 + thinCubes (B.erase (l,t)) :=
    (Finset.add_sum_erase B (fun e => (e.2-e.1)^3/12) he).symm
  rw [hs]
  have hpos := mul_pos (mul_pos (sub_pos.mpr hl) (sub_pos.mpr ht)) (sub_pos.mpr (hl.trans ht))
  linarith

theorem ThinCover.insert_boundary (h : ThinCover Z B) (r : Bool) (ha : a ∈ Z) :
    ∃ X : Bins, ThinCover Z X ∧ ThinBoundary X a ∧
      (∀ b, ThinBoundary B b → ThinBoundary X b) ∧
      thinCubes X ≤ thinCubes B ∧ thinCount r X ≤ thinCount r B + 3 := by
  by_cases hb : ThinBoundary B a
  · exact ⟨B,h,hb,fun _ h => h,le_rfl,Nat.le_add_right _ _⟩
  unfold ThinBoundary at hb
  push Not at hb
  obtain ⟨⟨l,t⟩,he,ht,hl⟩ := hb
  change a < t at ht
  change l < a at hl
  refine ⟨splitBin B l a t,h.split he hl ht ha,?_,?_,thinCubes_split he hl ht,?_⟩
  · intro e hf
    simp only [splitBin,Finset.mem_insert,Finset.mem_erase] at hf
    rcases hf with rfl|rfl|⟨hne,hf⟩
    · exact Or.inl le_rfl
    · exact Or.inr le_rfl
    rcases (h.sep _ hf _ he).resolve_left hne with h1|h1
    · exact Or.inl (h1.trans hl.le)
    exact Or.inr (ht.le.trans h1)
  · intro b hb e hf
    obtain ⟨f,hm,hf1,hf2⟩ := split_subset hl ht hf
    rw [Finset.insert_eq_of_mem he] at hm
    exact (hb f hm).imp (fun hv => hf2.trans hv) (fun hv => hv.trans hf1)
  · cases r
    · simp only [thinCount,Bool.false_eq_true,ite_false,splitBin]
      have h1 := Finset.card_insert_le (l,a) (insert (a,t) (B.erase (l,t)))
      have h2 := Finset.card_insert_le (a,t) (B.erase (l,t))
      have h3 := Finset.card_erase_le (s := B) (a := (l,t))
      omega
    exact runs_split_le _ _ _ _

end OracleCount.PseudoRegular
