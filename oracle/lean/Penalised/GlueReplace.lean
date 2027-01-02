module
public import Penalised.ErrorGrid
public import Penalised.BoundaryBlocks
import Mathlib.Tactic

/-! Replace a complete block of a global partition by an arbitrary local tiling.
The exterior is unchanged and the change of every additive functional is exact. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Local

private theorem scaled_bins {a b w : ℝ} {l : List Bin} (h : Tiles a b l)
    (s : ℝ) (hw : 0 < w) :
    ∃ C : Bins, a ≤ b ∧
      (∀ e ∈ C, s+w*a ≤ e.1 ∧ w ≤ e.2-e.1 ∧ e.2 ≤ s+w*b) ∧
      (∀ e ∈ C, ∀ f ∈ C, e = f ∨ e.2 ≤ f.1 ∨ f.2 ≤ e.1) ∧
      (∀ t ∈ Set.Ico (s+w*a) (s+w*b), ∃ e ∈ C, t ∈ Set.Ico e.1 e.2) ∧
      ∀ F : Bin → ℝ, (∑ e ∈ C, F e) = total (fun e => F (s+w*e.1,s+w*e.2)) l := by
  induction h with
  | nil a => exact ⟨∅, by simp [total]⟩
  | @cons a b c l hab _ ih =>
    obtain ⟨C,hbc,hsize,hsep,hcover,hsum⟩ := ih
    have hlen : w ≤ (s+w*b)-(s+w*a) := by nlinarith
    have hlt : s+w*a < s+w*b := by linarith
    refine ⟨insert (s+w*a,s+w*b) C, by linarith, ?_, ?_, ?_, ?_⟩
    · intro e he
      rcases Finset.mem_insert.mp he with rfl|he
      · exact ⟨le_rfl, hlen, by dsimp; gcongr⟩
      obtain ⟨h₁,h₂,h₃⟩ := hsize e he
      exact ⟨hlt.le.trans h₁,h₂,h₃⟩
    · intro e he f hf
      rcases Finset.mem_insert.mp he with rfl|he <;>
        rcases Finset.mem_insert.mp hf with rfl|hf
      · exact Or.inl rfl
      · exact Or.inr (Or.inl (hsize f hf).1)
      · exact Or.inr (Or.inr (hsize e he).1)
      · exact hsep e he f hf
    · intro t ht
      rcases lt_or_ge t (s+w*b) with hl|hr
      · exact ⟨_,Finset.mem_insert_self ..,ht.1,hl⟩
      obtain ⟨e,he,hte⟩ := hcover t ⟨hr,ht.2⟩
      exact ⟨e,Finset.mem_insert_of_mem he,hte⟩
    · intro F
      have hn : (s+w*a,s+w*b) ∉ C := fun hem => hlt.not_ge (hsize _ hem).1
      rw [Finset.sum_insert hn,hsum]
      simp [total]

theorem replace_block {D : Bins} {s w : ℝ} {J : ℕ} {l : List Bin}
    (hd : Valid w D) (hw : 0 < w) (hs : 0 ≤ s) (ht : s+w*J ≤ 1)
    (hc : HasCuts {s,s+w*J} D) (hl : Tiles 0 J l) :
    ∃ A, Valid w A ∧
      (∀ Z, HasCuts Z D → (∀ z ∈ Z, z ≤ s ∨ s+w*J ≤ z) → HasCuts Z A) ∧
      (∀ a b : ℝ, b ≤ s ∨ s+w*J ≤ a →
        A.filter (fun e => a ≤ e.1 ∧ e.2 ≤ b) =
          D.filter (fun e => a ≤ e.1 ∧ e.2 ≤ b)) ∧
      ∀ F : Bin → ℝ, (∑ e ∈ A, F e) = (∑ e ∈ D, F e) -
        (∑ e ∈ D.filter (fun e => s ≤ e.1 ∧ e.2 ≤ s+w*J), F e) +
        total (fun e => F (s+w*e.1,s+w*e.2)) l := by
  obtain ⟨C,_,hsize,hsep,hcover,hsum⟩ := scaled_bins hl s hw
  simp only [mul_zero,add_zero] at hsize hcover
  let I := D.filter (fun e => s ≤ e.1 ∧ e.2 ≤ s+w*J)
  let R := D \ I
  have hsub : R ⊆ D := Finset.sdiff_subset
  have hout : ∀ e ∈ R, e.2 ≤ s ∨ s+w*J ≤ e.1 := by
    intro e he
    have h := hsub he
    rcases hc s (by simp) e h with h₁ | h₁
    · exact Or.inl h₁
    rcases hc (s+w*J) (by simp) e h with h₂ | h₂
    · exact ((Finset.mem_sdiff.mp he).2 (Finset.mem_filter.mpr ⟨h,h₁,h₂⟩)).elim
    exact Or.inr h₂
  have hcross : ∀ e ∈ R, ∀ f ∈ C, e.2 ≤ f.1 ∨ f.2 ≤ e.1 := by
    intro e he f hf
    obtain ⟨hl',_,hr'⟩ := hsize f hf
    exact (hout e he).imp (fun h => h.trans hl') hr'.trans
  have hdis : Disjoint R C := by
    refine Finset.disjoint_left.mpr ?_
    intro e he hf
    exact (hd.1.proper e (hsub he)).2.1.not_ge ((hcross e he e hf).elim id id)
  refine ⟨R ∪ C, ⟨⟨?_,fun _ _ => ⟨trivial,trivial⟩,?_,?_⟩,?_⟩, ?_, ?_, ?_⟩
  · intro e he
    rcases Finset.mem_union.mp he with h|h
    · exact hd.1.proper e (hsub h)
    obtain ⟨h₁,h₂,h₃⟩ := hsize e h
    exact ⟨hs.trans h₁, by linarith, h₃.trans ht⟩
  · intro e he f hf
    rcases Finset.mem_union.mp he with he|he <;>
      rcases Finset.mem_union.mp hf with hf|hf
    · exact hd.1.sep e (hsub he) f (hsub hf)
    · exact Or.inr (hcross e he f hf)
    · exact Or.inr (hcross f hf e he).symm
    · exact hsep e he f hf
  · intro t ht'
    by_cases h : t ∈ Set.Ico s (s+w*J)
    · obtain ⟨e,he,hte⟩ := hcover t h
      exact ⟨e,Finset.mem_union_right _ he,hte⟩
    obtain ⟨e,he,hte⟩ := hd.1.covers t ht'
    refine ⟨e,Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨he,?_⟩),hte⟩
    intro hi
    obtain ⟨_,h₁,h₂⟩ := Finset.mem_filter.mp hi
    exact h ⟨h₁.trans hte.1,hte.2.trans_le h₂⟩
  · intro e he
    rcases Finset.mem_union.mp he with h|h
    · exact hd.2 e (hsub h)
    exact (hsize e h).2.1
  · intro Z hz hno z hmem e he
    rcases Finset.mem_union.mp he with h|h
    · exact hz z hmem e (hsub h)
    obtain ⟨h₁,_,h₂⟩ := hsize e h
    exact (hno z hmem).symm.imp h₂.trans (fun h' => h'.trans h₁)
  · intro a b hab
    ext e
    have hnot : a ≤ e.1 → e.2 ≤ b → e.1 < e.2 → s ≤ e.1 → e.2 ≤ s+w*J → False := by
      intro h₁ h₂ h₃ h₄ h₅
      rcases hab with h|h <;> linarith
    simp only [Finset.mem_filter,Finset.mem_union]
    constructor
    · rintro ⟨he,ha,hb⟩
      rcases he with he|he
      · exact ⟨hsub he,ha,hb⟩
      obtain ⟨h₁,h₂,h₃⟩ := hsize e he
      exact (hnot ha hb (by linarith) h₁ h₃).elim
    · rintro ⟨he,ha,hb⟩
      refine ⟨Or.inl (Finset.mem_sdiff.mpr ⟨he,?_⟩),ha,hb⟩
      intro hi
      obtain ⟨_,h₁,h₂⟩ := Finset.mem_filter.mp hi
      exact hnot ha hb (hd.1.proper e he).2.1 h₁ h₂
  · intro F
    have hI : I ⊆ D := Finset.filter_subset _ _
    rw [Finset.sum_union hdis, hsum, Finset.sum_sdiff_eq_sub hI]

end OracleCount.Penalised.Local
