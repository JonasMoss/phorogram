module
public import GridCounts.LongCover
import Mathlib.Tactic

/-! # Concatenating the covers of adjacent pieces

For oracle/notes/ratio-one-general.md, §§2–3. Work on a subinterval
until the last step. Keep the physical width and full reference
length of every window, even across boundaries between pieces.
-/

open MeasureTheory Set Real Filter
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

structure CoverBlock (n : ℕ) (T G a δ ζ R d l r : ℝ) (f : ℝ → ℝ) where
  k : ℕ
  m : ℕ
  p : ℕ
  W : Fin k → SampleWindow n T G a δ R f
  S : Fin m → ℝ × ℝ
  F : Fin p → ℝ × ℝ
  ordered : ∀ i j, i < j → (W i).U ≤ (W j).L
  window : ∀ i, l ≤ (W i).L ∧ (W i).U ≤ r ∧ (W i).Guarded ζ ∧
    (W i).U - (W i).L = d ∧ T*((W i).B-(W i).A) = 2*log (n:ℝ)^2
  short : ∀ i, 0 ≤ (S i).1 ∧ (S i).1 ≤ (S i).2 ∧ (S i).2 ≤ 1 ∧ (S i).2-(S i).1 ≤ 3*ζ
  separated : ∀ i j, i < j → (F i).2 ≤ (F j).1
  flat : ∀ i, l ≤ (F i).1 ∧ (F i).2 ≤ r ∧ ζ ≤ (F i).1 ∧ (F i).2 ≤ 1-ζ ∧
    flatLength δ ≤ T*((F i).2-(F i).1) ∧ BoundedSlope (F i).1 (F i).2 (2*δ) f
  cover : ∀ t ∈ Icc l r, (∃ i, t ∈ Icc (W i).L (W i).U) ∨
    (∃ i, t ∈ Icc (S i).1 (S i).2) ∨ (∃ i, t ∈ Icc (F i).1 (F i).2)

namespace CoverBlock

theorem append_order {α : Type} {k m : ℕ} {x : Fin k → α} {y : Fin m → α}
    (L U : α → ℝ) (hx : ∀ i j, i < j → U (x i) ≤ L (x j))
    (hy : ∀ i j, i < j → U (y i) ≤ L (y j))
    (hxy : ∀ i j, U (x i) ≤ L (y j)) :
    ∀ i j, i < j → U (Fin.append x y i) ≤ L (Fin.append x y j) := by
  intro i j
  cases i using Fin.addCases <;> cases j using Fin.addCases <;>
    simp only [Fin.append_left,Fin.append_right,Fin.lt_def,Fin.val_castAdd,Fin.val_natAdd] <;>
    intro hij
  · apply hx
    omega
  · apply hxy
  · omega
  · apply hy
    omega

variable {n : ℕ} {T G a δ ζ R d l b r : ℝ} {f : ℝ → ℝ}

/-- The common endpoint is allowed in both closed covers. -/
def append (hlb : l ≤ b) (hbr : b ≤ r) (x : CoverBlock n T G a δ ζ R d l b f) (y : CoverBlock n T G a δ ζ R d b r f) :
    CoverBlock n T G a δ ζ R d l r f where
  k := x.k + y.k
  m := x.m + y.m
  p := x.p + y.p
  W := Fin.append x.W y.W
  S := Fin.append x.S y.S
  F := Fin.append x.F y.F
  ordered := append_order SampleWindow.L SampleWindow.U x.ordered y.ordered
    (fun i j => (x.window i).2.1.trans (y.window j).1)
  window := by
    intro i
    cases i using Fin.addCases with
    | left i =>
      rw [Fin.append_left]
      exact ⟨(x.window i).1,(x.window i).2.1.trans hbr,(x.window i).2.2⟩
    | right i =>
      rw [Fin.append_right]
      exact ⟨le_trans hlb (y.window i).1,(y.window i).2⟩
  short := by
    intro i
    cases i using Fin.addCases with
    | left i => rw [Fin.append_left]; exact x.short i
    | right i => rw [Fin.append_right]; exact y.short i
  separated := append_order Prod.fst Prod.snd x.separated y.separated
    (fun i j => (x.flat i).2.1.trans (y.flat j).1)
  flat := by
    intro i
    cases i using Fin.addCases with
    | left i =>
      rw [Fin.append_left]
      exact ⟨(x.flat i).1,(x.flat i).2.1.trans hbr,(x.flat i).2.2⟩
    | right i =>
      rw [Fin.append_right]
      exact ⟨le_trans hlb (y.flat i).1,(y.flat i).2⟩
  cover := by
    rintro t ⟨hl,hr⟩
    rcases le_total t b with h|h
    · rcases x.cover t ⟨hl,h⟩ with ⟨i,hi⟩|⟨i,hi⟩|⟨i,hi⟩
      · exact .inl ⟨i.castAdd _,by rw [Fin.append_left]; exact hi⟩
      · exact .inr (.inl ⟨i.castAdd _,by rw [Fin.append_left]; exact hi⟩)
      · exact .inr (.inr ⟨i.castAdd _,by rw [Fin.append_left]; exact hi⟩)
    · rcases y.cover t ⟨h,hr⟩ with ⟨i,hi⟩|⟨i,hi⟩|⟨i,hi⟩
      · exact .inl ⟨Fin.natAdd _ i,by rw [Fin.append_right]; exact hi⟩
      · exact .inr (.inl ⟨Fin.natAdd _ i,by rw [Fin.append_right]; exact hi⟩)
      · exact .inr (.inr ⟨Fin.natAdd _ i,by rw [Fin.append_right]; exact hi⟩)

end CoverBlock
end OracleCount.GridCone
