import BinNumber.Cuts
import Mathlib.Tactic

/-! # Partitions as lists of bins

A partition is a list of touching bins. Lists are easier to build and to refine than cut vectors.
`to_cuts` and `of_cuts` go back and forth. `refine` splits bins until there are k of them. -/

open Set
noncomputable section
namespace OracleCount.ShortBins
open BinNumber

/-- Touching bins of width at least w that lead from a to b. -/
inductive Chain (w : ℝ) : ℝ → ℝ → List (ℝ × ℝ) → Prop
  | nil (a : ℝ) : Chain w a a []
  | cons {a r b : ℝ} {l : List (ℝ × ℝ)} (h : w ≤ r - a) (t : Chain w r b l) :
      Chain w a b ((a, r) :: l)

/-- The sum of φ over the bins. -/
def total (φ : ℝ × ℝ → ℝ) (l : List (ℝ × ℝ)) : ℝ := (l.map φ).sum

@[simp] theorem total_nil (φ : ℝ × ℝ → ℝ) : total φ [] = 0 := rfl
@[simp] theorem total_cons (φ : ℝ × ℝ → ℝ) (e : ℝ × ℝ) (l : List (ℝ × ℝ)) :
    total φ (e :: l) = φ e + total φ l := by simp [total]

variable {w a b r : ℝ} {l : List (ℝ × ℝ)} {k : ℕ}

theorem Chain.le (h : Chain w a b l) (hw : 0 ≤ w) : a ≤ b := by
  induction h with
  | nil a => exact le_rfl
  | cons h _ ih => linarith

theorem Chain.append {c : ℝ} {l' : List (ℝ × ℝ)} (h : Chain w a b l) (h' : Chain w b c l') :
    Chain w a c (l ++ l') := by
  induction h with
  | nil a => exact h'
  | cons h _ ih => exact .cons h (ih h')

theorem total_append (φ : ℝ × ℝ → ℝ) (l l' : List (ℝ × ℝ)) :
    total φ (l ++ l') = total φ l + total φ l' := by simp [total]

/-- A list of bins gives cuts. -/
theorem Chain.cuts (h : Chain w a b l) : ∃ c : Fin (l.length+1) → ℝ, c 0 = a ∧
    c (Fin.last _) = b ∧ (∀ j : Fin l.length, w ≤ c j.succ - c j.castSucc) ∧
    ∀ φ : ℝ × ℝ → ℝ, ∑ j : Fin l.length, φ (c j.castSucc, c j.succ) = total φ l := by
  induction h with
  | nil a => exact ⟨fun _ => a, rfl, rfl, fun j => j.elim0, fun φ => rfl⟩
  | @cons a r b l h t ih =>
    obtain ⟨c, h0, h1, h2, h3⟩ := ih
    refine ⟨Fin.cons (α := fun _ => ℝ) a c, rfl, ?_, ?_, ?_⟩
    · exact h1
    · intro j
      refine Fin.cases ?_ (fun i => ?_) j
      · simpa [h0] using h
      · have := h2 i
        rw [← Fin.succ_castSucc, Fin.cons_succ, Fin.cons_succ]; exact this
    · intro φ
      rw [total_cons, ← h3 φ]
      simp only [List.length_cons]
      rw [Fin.sum_univ_succ]
      congr 1
      simp [h0]

theorem to_cuts (h : Chain w 0 1 l) (hk : l.length = k) : ∃ c : Fin (k+1) → ℝ, WideCuts w c ∧
    ∀ φ : ℝ × ℝ → ℝ, ∑ j : Fin k, φ (c j.castSucc, c j.succ) = total φ l := by
  subst hk
  obtain ⟨c, h0, h1, h2, h3⟩ := h.cuts
  exact ⟨c, ⟨h0, h1, h2⟩, h3⟩

theorem of_steps : ∀ {k : ℕ} (c : Fin (k+1) → ℝ), (∀ j : Fin k, w ≤ c j.succ - c j.castSucc) →
    ∃ l, Chain w (c 0) (c (Fin.last k)) l ∧ l.length = k ∧
      ∀ φ : ℝ × ℝ → ℝ, ∑ j : Fin k, φ (c j.castSucc, c j.succ) = total φ l := by
  intro k
  induction k with
  | zero => exact fun c _ => ⟨[], .nil _, rfl, fun φ => rfl⟩
  | succ k ih =>
    intro c hc
    obtain ⟨l, h1, h2, h3⟩ := ih (Fin.tail c) fun j => hc j.succ
    refine ⟨(c 0, c 1) :: l, .cons (by simpa using hc 0) ?_, by simp [h2], fun φ => ?_⟩
    · simpa [Fin.tail] using h1
    · rw [total_cons, ← h3 φ, Fin.sum_univ_succ]
      rfl

theorem of_cuts {c : Fin (k+1) → ℝ} (h : WideCuts w c) : ∃ l, Chain w 0 1 l ∧ l.length = k ∧
    ∀ φ : ℝ × ℝ → ℝ, ∑ j : Fin k, φ (c j.castSucc, c j.succ) = total φ l := by
  obtain ⟨l, h1, h2, h3⟩ := of_steps c h.wide
  rw [h.first, h.last] at h1
  exact ⟨l, h1, h2, h3⟩

/-! ### Splitting bins -/

/-- φ does not decrease when a bin is cut in two. -/
def Splits (φ : ℝ × ℝ → ℝ) : Prop := ∀ a m b, a < m → m < b → φ (a, b) ≤ φ (a, m) + φ (m, b)

/-- One bin in j pieces. -/
theorem split_one (hw : 0 < w) {φ : ℝ × ℝ → ℝ} (hφ : Splits φ) : ∀ (j : ℕ) (a b : ℝ), 1 ≤ j →
    j * w ≤ b - a → ∃ l, Chain w a b l ∧ l.length = j ∧ φ (a, b) ≤ total φ l := by
  intro j
  induction j with
  | zero => intro a b h; omega
  | succ j ih =>
    intro a b _ h
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · exact ⟨[(a, b)], .cons (by simpa using h) (.nil _), rfl, by simp⟩
    · push_cast at h
      obtain ⟨l, h1, h2, h3⟩ := ih (a+w) b hj (by linarith)
      have hj' : (1:ℝ) ≤ j := by exact_mod_cast hj
      refine ⟨(a, a+w) :: l, .cons (by linarith) h1, by simp [h2], ?_⟩
      rw [total_cons]
      have := hφ a (a+w) b (by linarith) (by nlinarith)
      linarith

/-- The largest number of pieces of width w. -/
def cap (w : ℝ) (l : List (ℝ × ℝ)) : ℕ := (l.map fun e => ⌊(e.2 - e.1)/w⌋₊).sum

theorem Chain.cap_ge (h : Chain w a b l) (hw : 0 < w) :
    (b - a)/w - l.length ≤ cap w l ∧ l.length ≤ cap w l := by
  induction h with
  | nil a => simp [cap]
  | @cons a r b l h t ih =>
    have h1 := Nat.lt_floor_add_one ((r-a)/w)
    have h2 : 1 ≤ ⌊(r-a)/w⌋₊ := Nat.le_floor (by rw [Nat.cast_one, le_div_iff₀ hw]; linarith)
    simp only [cap, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    refine ⟨?_, by omega⟩
    push_cast at ih ⊢
    have e : (b-a)/w = (b-r)/w + (r-a)/w := by ring
    rw [e]; linarith [ih.1]

/-- Any number of bins between the length and the capacity can be reached by splitting. -/
theorem Chain.refine (h : Chain w a b l) (hw : 0 < w) {φ : ℝ × ℝ → ℝ} (hφ : Splits φ) :
    ∀ k, l.length ≤ k → k ≤ cap w l → ∃ l', Chain w a b l' ∧ l'.length = k ∧
      total φ l ≤ total φ l' := by
  induction h with
  | nil a => intro k _ h2; exact ⟨[], .nil _, by simp [cap] at h2 ⊢; omega, le_rfl⟩
  | @cons a r b l h t ih =>
    intro k h1 h2
    have h3 : 1 ≤ ⌊(r-a)/w⌋₊ := Nat.le_floor (by rw [Nat.cast_one, le_div_iff₀ hw]; linarith)
    have h4 := (t.cap_ge hw).2
    simp only [List.length_cons] at h1
    simp only [cap, List.map_cons, List.sum_cons] at h2
    change k ≤ _ + cap w l at h2
    let j := min ⌊(r-a)/w⌋₊ (k - l.length)
    obtain ⟨l₁, a1, a2, a3⟩ := split_one hw hφ j a r (by omega) (by
      have : (j:ℝ) ≤ (r-a)/w := (Nat.cast_le.mpr (min_le_left _ _)).trans
        (Nat.floor_le (div_nonneg (by linarith) hw.le))
      rwa [le_div_iff₀ hw] at this)
    obtain ⟨l₂, b1, b2, b3⟩ := ih (k-j) (by omega) (by omega)
    refine ⟨l₁ ++ l₂, a1.append b1, by rw [List.length_append]; omega, ?_⟩
    rw [total_cons, total_append]; linarith

end OracleCount.ShortBins
