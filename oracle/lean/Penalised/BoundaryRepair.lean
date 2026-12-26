module
public import Penalised.Comparison
import Mathlib.Tactic

/-! Impose a prescribed boundary by absorbing a neighbour on each side
where a split would otherwise leave less than the minimum width. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised

variable {w z a b t : ℝ} {C B : Bins}

private theorem previous (h : FreePartition B) (he : (a,b) ∈ B) (ha : 0 < a) :
    ∃ l, (l,a) ∈ B := by
  obtain ⟨g₀, hg₀, hm₀⟩ := h.covers 0 (by simp)
  obtain ⟨g, hg, hmax⟩ := Finset.exists_max_image (B.filter fun g => g.1 < a) Prod.snd
    ⟨g₀, Finset.mem_filter.mpr ⟨hg₀, hm₀.1.trans_lt ha⟩⟩
  obtain ⟨hB, hlt⟩ := Finset.mem_filter.mp hg
  have hab : a < b := (h.proper _ he).2.1
  have hb : b ≤ 1 := (h.proper _ he).2.2
  have hle : g.2 ≤ a := by
    rcases h.sep g hB _ he with rfl | h' | h'
    · exact (lt_irrefl a hlt).elim
    · exact h'
    · exact (hlt.not_ge (hab.le.trans h')).elim
  have heq : g.2 = a := by
    refine hle.antisymm ?_
    by_contra! hgt
    obtain ⟨g', hg', he'⟩ := h.next hB (by linarith)
    have h₁ := hmax g' (Finset.mem_filter.mpr ⟨hg', he' ▸ hgt⟩)
    exact ((h.proper _ hg').2.1.trans_le h₁).ne he'
  exact ⟨g.1, by rw [← heq]; exact hB⟩

/-- A distinguished bin and its unaffected complement. -/
private structure Span (C B : Bins) (w z a b : ℝ) (k : ℕ) : Prop where
  valid : Valid w B
  mem : (a,b) ∈ B
  rest : B.erase (a,b) ⊆ C
  card : C.card ≤ (B.erase (a,b)).card + k
  localize : ∀ e ∈ C, e ∉ B.erase (a,b) → z-3*w ≤ e.1 ∧ e.2 ≤ z+3*w

private theorem Span.grow {k : ℕ} {l r : ℝ} (h : Span C B w z a b k)
    (hl : z-3*w ≤ l) (hr : r ≤ z+3*w)
    {u v : ℝ} (hnB : (u,v) ∉ B) (hw : w ≤ v-u) (hp : FreePartition
      (insert (u,v) ((B.erase (a,b)).erase (l,r)))) :
    Span C (insert (u,v) ((B.erase (a,b)).erase (l,r))) w z u v (k+1) := by
  let R := (B.erase (a,b)).erase (l,r)
  have hsub : R ⊆ B.erase (a,b) := Finset.erase_subset _ _
  have hn : (u,v) ∉ R := by
    intro hu
    exact hnB (Finset.mem_erase.mp (hsub hu)).2
  have heq : (insert (u,v) R).erase (u,v) = R := Finset.erase_insert hn
  refine ⟨⟨hp,?_⟩, Finset.mem_insert_self .., ?_, ?_, ?_⟩
  · intro e hE
    rcases Finset.mem_insert.mp hE with rfl|hE
    · exact hw
    exact h.valid.2 _ (Finset.mem_erase.mp (hsub hE)).2
  · rw [heq]; exact hsub.trans h.rest
  · rw [heq]
    have hc : (B.erase (a,b)).card ≤ R.card+1 := by
      unfold R
      rw [Finset.card_erase_eq_ite (s := B.erase (a,b))]
      split <;> omega
    have := h.card
    omega
  · rw [heq]
    intro e hem hne
    by_cases eq : e = (l,r)
    · subst e; exact ⟨hl,hr⟩
    exact h.localize e hem fun h' => hne (Finset.mem_erase.mpr ⟨eq,h'⟩)

private theorem larger_not_mem (h : FreePartition B) (he : (a,b) ∈ B) (ht : b < t) :
    (a,t) ∉ B := by
  intro hm
  have hab : a < b := (h.proper _ he).2.1
  rcases h.sep _ he _ hm with eq|hl|hr
  · exact ht.ne (congrArg Prod.snd eq)
  · exact hab.not_ge hl
  · exact (hab.trans ht).not_ge hr

private theorem left_span (_hw : 0 < w) (hz : w ≤ z) (hc : Valid w C)
    (hf : ∀ e ∈ C, e.1 ≤ z+w → z-w ≤ e.2 → e.2-e.1 ≤ 2*w)
    (he : (a,b) ∈ C) (ha : a < z) (hb : z < b) :
    ∃ B l, Span C B w z l b 2 ∧ z-3*w ≤ l ∧ w ≤ z-l := by
  have he' : b-a ≤ 2*w := hf _ he (by dsimp;linarith) (by dsimp;linarith)
  have h₀ : Span C C w z a b 1 := by
    refine ⟨hc,he,Finset.erase_subset _ _,(Finset.card_erase_add_one he).symm.le,?_⟩
    intro e hem hne
    have eq : e = (a,b) := by
      by_contra h
      exact hne (Finset.mem_erase.mpr ⟨h,hem⟩)
    subst e; dsimp; constructor <;> linarith
  by_cases h : w ≤ z-a
  · exact ⟨_,a,{h₀ with card := by linarith [h₀.card]},by linarith,h⟩
  obtain ⟨l,hl⟩ := previous hc.1 he (by linarith)
  have hl' : w ≤ a-l := hc.2 _ hl
  have hl'' : a-l ≤ 2*w := hf _ hl (by dsimp; linarith) (by dsimp; linarith)
  have hp := hc.1.merge hl he
  unfold mergeBin at hp
  rw [Finset.erase_right_comm] at hp
  exact ⟨_,l,h₀.grow (l := l) (r := a) (by linarith) (by linarith)
    (larger_not_mem hc.1 hl (by linarith)) (by linarith) hp,by linarith,by linarith⟩

private theorem right_span (_hw : 0 < w) (hz' : z ≤ 1-w)
    (hf : ∀ e ∈ C, e.1 ≤ z+w → z-w ≤ e.2 → e.2-e.1 ≤ 2*w)
    (h : Span C B w z a b 2) (ha : w ≤ z-a) (hb : z < b) (hb' : b ≤ z+3*w) :
    ∃ B' r, Span C B' w z a r 3 ∧ r ≤ z+3*w ∧ w ≤ r-z := by
  by_cases hx : w ≤ b-z
  · exact ⟨_,b,{h with card := by linarith [h.card]},hb',hx⟩
  obtain ⟨⟨x,r⟩,hr,heq⟩ := h.valid.1.next h.mem (by dsimp; linarith)
  change x = b at heq
  subst x
  have hr' : w ≤ r-b := h.valid.2 _ hr
  have hC : (b,r) ∈ C := h.rest (Finset.mem_erase.mpr
    ⟨fun eq => (show b ≠ a by linarith) (congrArg Prod.fst eq),hr⟩)
  have hr'' : r-b ≤ 2*w := hf _ hC (by dsimp; linarith) (by dsimp; linarith)
  exact ⟨_,r,h.grow (l := b) (r := r) (by linarith) (by linarith)
    (larger_not_mem h.valid.1 h.mem (by linarith)) (by linarith)
    (h.valid.1.merge h.mem hr),by linarith,by linarith⟩

/-- Force a boundary at z. The affected bins, both old and new, lie in the
same six-width interval. -/
theorem boundary_repair (hw : 0 < w) (hz : w ≤ z) (hz' : z ≤ 1-w) (hc : Valid w C)
    (hf : ∀ e ∈ C, e.1 ≤ z+w → z-w ≤ e.2 → e.2-e.1 ≤ 2*w) :
    ∃ D : Bins, Valid w D ∧ (∀ e ∈ D, e.2 ≤ z ∨ z ≤ e.1) ∧
      (C \ D).card ≤ 3 ∧ (D \ C).card ≤ 2 ∧
      (∀ e ∈ D, e ∉ C → z-3*w ≤ e.1 ∧ e.2 ≤ z+3*w) ∧
      (∀ e ∈ C, e ∉ D → z-3*w ≤ e.1 ∧ e.2 ≤ z+3*w) := by
  by_cases h : ∀ e ∈ C, e.2 ≤ z ∨ z ≤ e.1
  · exact ⟨C,hc,h,by simp,by simp,fun _ hm hn => (hn hm).elim,fun _ hm hn => (hn hm).elim⟩
  push Not at h
  obtain ⟨⟨a,b⟩,he,hb,ha⟩ := h
  dsimp only at hb ha
  obtain ⟨B,l,hl,hl₁,hl₂⟩ := left_span hw hz hc hf he ha hb
  have hw' : b-a ≤ 2*w := hf _ he (by dsimp; linarith) (by dsimp; linarith)
  obtain ⟨F,r,hs,hr₁,hr₂⟩ := right_span hw hz' hf hl hl₂ hb (by linarith)
  let D := splitBin F l z r
  have hd : Valid w D := (hs.valid.split hw hs.mem hl₂ hr₂).1
  have hsub : F.erase (l,r) ⊆ D := fun _ hm =>
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm)
  have hnew : D \ C ⊆ {(l,z),(z,r)} := by
    intro e hem
    obtain ⟨hm,hn⟩ := Finset.mem_sdiff.mp hem
    simp only [D,splitBin,Finset.mem_insert] at hm
    rcases hm with rfl|rfl|hm
    · simp
    · simp
    exact (hn (hs.rest hm)).elim
  refine ⟨D,hd,?_,?_,?_,?_,?_⟩
  · intro e hem
    have hlz : (l,z) ∈ D := Finset.mem_insert_self ..
    rcases hd.1.sep _ hem _ hlz with rfl|h₁|h₁
    · exact Or.inl le_rfl
    · exact Or.inl (h₁.trans (by dsimp;linarith))
    exact Or.inr h₁
  · have hle := Finset.card_le_card (Finset.sdiff_subset_sdiff (Finset.Subset.refl C) hsub)
    have heq := Finset.card_sdiff_add_card_eq_card hs.rest
    have := hs.card
    omega
  · refine (Finset.card_le_card hnew).trans ?_
    exact (Finset.card_insert_le _ _).trans (by simp)
  · intro e hem hn
    have he' := hnew (Finset.mem_sdiff.mpr ⟨hem,hn⟩)
    simp only [Finset.mem_insert,Finset.mem_singleton] at he'
    rcases he' with rfl|rfl <;> dsimp <;> constructor <;> linarith
  · exact fun e hem hn => hs.localize e hem fun ht => hn (hsub ht)

end OracleCount.Penalised
