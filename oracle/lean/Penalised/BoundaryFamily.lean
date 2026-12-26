module
public import Penalised.BoundaryRefine
import Mathlib.Tactic

/-! A common pre-refinement and disjoint repair windows. -/
open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.Penalised

variable {B C D : Bins} {w z : ℝ} {Z : Finset ℝ} {n : ℕ}

def SeparatedCuts (w : ℝ) (Z : Finset ℝ) : Prop :=
  (∀ z ∈ Z, w ≤ z ∧ z ≤ 1-w) ∧
  ∀ z ∈ Z, ∀ y ∈ Z, z ≠ y → 6*w ≤ |z-y|

def HasCuts (Z : Finset ℝ) (B : Bins) : Prop :=
  ∀ z ∈ Z, ∀ e ∈ B, e.2 ≤ z ∨ z ≤ e.1

def LocalHeights (X : Fin n → ℝ) (w z v L : ℝ) : Prop :=
  ∀ l r, 0 ≤ l → r ≤ 1 → z-3*w ≤ l → r ≤ z+3*w →
    w ≤ r-l → |sampleHeight X l r - v| ≤ L

theorem refine_at_cuts (hb : Valid w B) (hw : 0 < w) (Z : Finset ℝ) :
    ∃ C, Valid w C ∧ Refines C B ∧ C.card ≤ B.card + 5*Z.card ∧
      ∀ z ∈ Z, FineAt w z C := by
  induction Z using Finset.induction_on with
  | empty => exact ⟨B,hb,fun e he => ⟨e,he,le_rfl,le_rfl⟩,by simp,by simp⟩
  | @insert z Z hz ih =>
    obtain ⟨C,hc,hcb,hk,hf⟩ := ih
    obtain ⟨D,hd,hdc,hl,hz'⟩ := exists_fineAt_five (z := z) hc hw
    refine ⟨D,hd,hdc.trans hcb,by rw [Finset.card_insert_of_notMem hz]; omega,?_⟩
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl|hy
    · exact hz'
    · exact (hf y hy).mono hdc

def ChangedOnly (w : ℝ) (Z : Finset ℝ) (C D : Bins) :=
  ∀ e ∈ C, e ∉ D → ∃ z ∈ Z, z-3*w ≤ e.1 ∧ e.2 ≤ z+3*w

theorem ChangedOnly.chain (h : ChangedOnly w {z} B C) (g : ChangedOnly w Z C D) :
    ChangedOnly w (insert z Z) B D := by
  intro e he hn
  by_cases hc : e ∈ C
  · obtain ⟨y,hy,hl,hr⟩ := g e hc hn
    exact ⟨y,Finset.mem_insert_of_mem hy,hl,hr⟩
  · obtain ⟨y,hy,hl,hr⟩ := h e he hc
    exact ⟨y,Finset.mem_insert.mpr (.inl (Finset.mem_singleton.mp hy)),hl,hr⟩

theorem ChangedOnly.preserves (hw : 0 < w) (h : ChangedOnly w Z D C)
    (hs : ∀ y ∈ Z, 6*w ≤ |z-y|) (hf : FineAt w z C) : FineAt w z D := by
  intro e he hl hr
  by_cases hc : e ∈ C
  · exact hf e hc hl hr
  obtain ⟨y,hy,h₁,h₂⟩ := h e he hc
  rcases le_abs.mp (hs y hy) with h'|h' <;> linarith

theorem ChangedOnly.add_sq (h : ChangedOnly w Z B C) (g : ChangedOnly w {z} C D)
    (hs : ∀ y ∈ Z, 6*w ≤ |z-y|) (hb : FreePartition B)
    (hc : FreePartition C) (hd : FreePartition D) (X : Fin n → ℝ)
    {x : ℝ} (hx : x ∈ Ico (0:ℝ) 1) :
    (histogram X B x - histogram X D x)^2 =
      (histogram X B x - histogram X C x)^2 + (histogram X C x - histogram X D x)^2 := by
  obtain ⟨e,he,hex⟩ := hb.covers x hx
  obtain ⟨b,hb',hbx⟩ := hc.covers x hx
  by_cases hec : e ∈ C
  · rw [hb.histogram_eq X he hex,hc.histogram_eq X hec hex]; ring
  by_cases hbd : b ∈ D
  · rw [hc.histogram_eq X hb' hbx,hd.histogram_eq X hbd hbx]; ring
  obtain ⟨y,hy,h₁,h₂⟩ := h e he hec
  obtain ⟨u,hu,h₃,h₄⟩ := g b hb' hbd
  obtain rfl := Finset.mem_singleton.mp hu
  rcases le_abs.mp (hs y hy) with h'|h' <;> linarith [hex.1,hex.2,hbx.1,hbx.2]

end OracleCount.Penalised
