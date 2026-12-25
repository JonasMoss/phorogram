module

public import FreeCuts.Basic

/-!
# The loss relative to the constant histogram 1

`dev n p = i/n - t` is the deviation of the knot `p = (t, i)` from the diagonal. On a bin of length
`h` the height is `1 + Δdev/h`, so the loss is that of the function 1 plus
`((Δdev)² - 2 Δdev (∫ f - h)) / h`.
-/

open MeasureTheory Set
noncomputable section
@[expose] public section
namespace FreeCuts

variable {n : ℕ} {X : Fin n → ℝ} {f : ℝ → ℝ} {p q z : Knot} {s u v : List Knot}

/-- Deviation of a knot from the diagonal. -/
def dev (n : ℕ) (p : Knot) : ℝ := (p.2 : ℝ) / n - p.1

/-- What a bin costs more than the function 1. -/
def binExcess (f : ℝ → ℝ) (n : ℕ) (p q : Knot) : ℝ :=
  ((dev n q - dev n p) ^ 2 -
    2 * (dev n q - dev n p) * ((∫ x in p.1..q.1, f x) - (q.1 - p.1))) / (q.1 - p.1)

def excess (f : ℝ → ℝ) (n : ℕ) : List Knot → ℝ
  | p :: q :: s => binExcess f n p q + excess f n (q :: s)
  | _ => 0

theorem height_eq (hn : 0 < n) (h : p.1 < q.1) :
    height n p q = 1 + (dev n q - dev n p) / (q.1 - p.1) := by
  have : 0 < q.1 - p.1 := sub_pos.2 h
  unfold height dev; field_simp; ring

theorem binLoss_eq (hn : 0 < n) (h : p.1 < q.1) :
    binLoss f n p q = binExcess f n p q + ((q.1 - p.1) - 2 * ∫ x in p.1..q.1, f x) := by
  have : 0 < q.1 - p.1 := sub_pos.2 h
  rw [binLoss, height_eq hn h, binExcess]
  generalize dev n q - dev n p = d
  generalize q.1 - p.1 = h at *
  field_simp; ring

theorem loss_eq_excess (hn : 0 < n) (hf : ∀ a b, IntervalIntegrable f volume a b)
    (s : List Knot) (p : Knot) (hs : (p :: s).IsChain fun p q => p.1 < q.1 ∧ p.2 ≤ q.2) :
    loss f n (p :: s) = excess f n (p :: s) + ((((p :: s).getLast (by simp)).1 - p.1) -
      2 * ∫ x in p.1..((p :: s).getLast (by simp)).1, f x) := by
  induction s generalizing p with
  | nil => simp [loss, excess]
  | cons q s ih =>
    rw [List.isChain_cons_cons] at hs
    rw [loss, excess, ih q hs.2, binLoss_eq hn hs.1.1, List.getLast_cons (by simp : q :: s ≠ []),
      ← intervalIntegral.integral_add_adjacent_intervals (hf p.1 q.1)
        (hf q.1 ((q :: s).getLast (by simp)).1)]
    ring

/-- The loss of a histogram is the loss `-1` of the function 1 plus the excess. -/
theorem IsPartition.loss_eq (hn : 0 < n) (hf : IsDensity f) (h : IsPartition X s) :
    loss f n s = excess f n s - 1 := by
  obtain ⟨p, s, rfl⟩ : ∃ p t, s = p :: t := by
    cases s with
    | nil => simpa using h.first
    | cons p t => exact ⟨p, t, rfl⟩
  have h0 : p = (0, 0) := by simpa using h.first
  have h1 : (p :: s).getLast (by simp) = (1, n) := by
    have := h.last; rw [List.getLast?_eq_some_getLast (by simp)] at this; simpa using this
  rw [loss_eq_excess hn (fun a b => hf.integrable.intervalIntegrable) s p h.chain, h1, h0]
  simp only [hf.total]; ring

end FreeCuts
