module
public import Penalised.Comparison
import Mathlib.Tactic

/-! Local refinement at a prescribed boundary. Each new left endpoint lies within
two minimum widths of the boundary, so at most five splits are possible. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised

variable {w z : ℝ} {B C : Bins}

def FineAt (w z : ℝ) (B : Bins) : Prop :=
  ∀ e ∈ B, e.1 ≤ z+w → z-w ≤ e.2 → e.2-e.1 ≤ 2*w

theorem FineAt.mono (h : FineAt w z B) (hr : Refines C B) : FineAt w z C := by
  intro e he hl hu
  obtain ⟨b,hb,h₁,h₂⟩ := hr e he
  linarith [h b hb (h₁.trans hl) (hu.trans h₂)]

private theorem pack (h : Valid w B) (k : ℕ) {s : Finset ℝ} {a b : ℝ}
    (hk : s.card = k) (hab : a ≤ b+w)
    (hs : ∀ x ∈ s, a ≤ x ∧ x ≤ b ∧ ∃ y, (x,y) ∈ B) :
    a + k*w ≤ b+w := by
  induction k generalizing s a with
  | zero => simpa
  | succ k ih =>
    have hn : s.Nonempty := Finset.card_pos.mp (by omega)
    let x := s.min' hn
    have hx : x ∈ s := s.min'_mem hn
    obtain ⟨hl,hu,y,hy⟩ := hs x hx
    have hxy : w ≤ y-x := h.2 _ hy
    have hrest : ∀ t ∈ s.erase x, x+w ≤ t ∧ t ≤ b ∧ ∃ u, (t,u) ∈ B := by
      intro t ht
      obtain ⟨hne,hm⟩ := Finset.mem_erase.mp ht
      obtain ⟨_,htb,u,hu'⟩ := hs t hm
      refine ⟨?_,htb,u,hu'⟩
      have hxt : x ≤ t := s.min'_le _ hm
      have htu := (h.1.proper _ hu').2.1
      have hsep := h.1.sep _ hy _ hu'
      simp only [Prod.mk.injEq] at hsep htu
      rcases hsep with he | he | he
      · exact (hne he.1.symm).elim
      · linarith
      · linarith
    have hh := ih (by rw [Finset.card_erase_of_mem hx,hk]; omega)
      (by linarith : x+w ≤ b+w) hrest
    push_cast
    linarith

theorem exists_fineAt_five (h : Valid w B) (hw : 0 < w) :
    ∃ C : Bins, Valid w C ∧ Refines C B ∧ C.card ≤ B.card + 5 ∧ FineAt w z C := by
  by_contra hn
  have grow (k : ℕ) (hk : k ≤ 6) : ∃ C : Bins, Valid w C ∧ Refines C B ∧
      C.card = B.card + k ∧ ∃ s : Finset ℝ, s.card = k ∧
        ∀ x ∈ s, z-2*w ≤ x ∧ x ≤ z+2*w ∧ ∃ y, (x,y) ∈ C := by
    induction k with
    | zero => exact ⟨B,h,fun e he => ⟨e,he,le_rfl,le_rfl⟩,rfl,∅,rfl,by simp⟩
    | succ k ih =>
      obtain ⟨C,hc,hr,hcard,s,hs,hcut⟩ := ih (by omega)
      have hbad : ¬ FineAt w z C := fun hf => hn ⟨C,hc,hr,by omega,hf⟩
      unfold FineAt at hbad
      push Not at hbad
      obtain ⟨⟨l,r⟩,he,hl,hu,hbig⟩ := hbad
      change l ≤ z+w at hl
      change z-w ≤ r at hu
      change 2*w < r-l at hbig
      let t := max (l+w) (z-2*w)
      have ht : w ≤ t-l := by linarith [show l+w ≤ t from le_max_left _ _]
      have ht' : t ≤ r-w := max_le (by linarith) (by linarith)
      obtain ⟨hd,hdc,hnew⟩ := hc.split (x := t) hw he ht (by linarith)
      have hnot : t ∉ s := by
        intro hm
        obtain ⟨_,_,y,hy⟩ := hcut t hm
        have hsep := hc.1.sep _ he _ hy
        have hty := (hc.1.proper _ hy).2.1
        simp only [Prod.mk.injEq] at hsep hty
        rcases hsep with heq | heq | heq
        · linarith [heq.1]
        · linarith
        · linarith
      refine ⟨_,hd,hdc.trans hr,by omega,insert t s,by rw [Finset.card_insert_of_notMem hnot,hs],?_⟩
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hm
      · exact ⟨le_max_right _ _,max_le (by linarith) (by linarith),r,by simp [splitBin]⟩
      obtain ⟨h₁,h₂,y,hy⟩ := hcut x hm
      refine ⟨h₁,h₂,?_⟩
      by_cases heq : (x,y) = (l,r)
      · have hx' : x = l := (Prod.mk.inj heq).1
        exact ⟨t,by simp [splitBin,hx']⟩
      · exact ⟨y,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨heq,hy⟩))⟩
  obtain ⟨C,hc,_,_,s,hs,hcut⟩ := grow 6 le_rfl
  have hi := pack hc 6 hs (by linarith : z-2*w ≤ z+2*w+w) hcut
  norm_num at hi
  linarith

theorem exists_fineAt (h : Valid w B) (hw : 0 < w) :
    ∃ C : Bins, Valid w C ∧ Refines C B ∧ C.card ≤ B.card + 10 ∧ FineAt w z C := by
  obtain ⟨C,hc,hr,hk,hf⟩ := exists_fineAt_five (z := z) h hw
  exact ⟨C,hc,hr,by omega,hf⟩

end OracleCount.Penalised
