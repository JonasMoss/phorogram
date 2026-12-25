module

public import TameBins.GapLastInterface
import Mathlib.Tactic

/-!
# No empty bin before an occupied one

`noEmpty`: if the bin before an occupied bin is empty, then the knot between them can be left out. The
occupied bin gets longer, and it grows to the side where `f` is larger. So the loss falls.
-/

open MeasureTheory Set
noncomputable section
@[expose] public section
namespace TameBins.Last.Types
open Edge (Kind)
open FreeCuts (Knot below upto loss binLoss height)

variable {k : Kind} {f : ℝ → ℝ} {R : ℝ} {n : ℕ} {p q r : Knot}

theorem isOpen_zone (R : ℝ) (k : Kind) : IsOpen (zone R k) := by
  cases k
  exacts [isOpen_Ioo, isOpen_Ioi]

theorem antitone (h : Near k f R) : AntitoneOn f (zone R k) :=
  antitoneOn_of_deriv_nonpos (convex_iff_ordConnected.2 (ordConnected_zone R k)) h.anal.continuousOn
    (fun x hx => ((h.anal x (interior_subset hx)).differentiableAt).differentiableWithinAt)
    fun x hx => (h.falls x (interior_subset hx)).le

/-- An occupied bin gets better if its left end moves to the left. -/
theorem binLoss_longer (h : Near k f R) (hf : Density f) (hn : 0 < n) (hp : p.1 ∈ zone R k)
    (hr : r.1 ∈ zone R k) (h1 : p.1 < q.1) (h2 : q.1 < r.1) (hpq : p.2 = q.2) (hqr : q.2 < r.2) :
    binLoss f n p r < binLoss f n q r := by
  have hi {a b : ℝ} : IntervalIntegrable f volume a b := hf.integrable.intervalIntegrable
  have hZ {x : ℝ} (hx : x ∈ Icc p.1 r.1) : x ∈ zone R k := (ordConnected_zone R k).out hp hr hx
  have hq := hZ ⟨h1.le, h2.le⟩
  have a1 : f q.1 * (q.1 - p.1) ≤ ∫ x in p.1..q.1, f x := by
    have := intervalIntegral.integral_mono_on h1.le (intervalIntegrable_const (c := f q.1)) hi
      fun x hx => (antitone h) (hZ ⟨hx.1, hx.2.trans h2.le⟩) hq hx.2
    simpa [mul_comm] using this
  have a2 : ∫ x in q.1..r.1, f x ≤ f q.1 * (r.1 - q.1) := by
    have := intervalIntegral.integral_mono_on h2.le hi (intervalIntegrable_const (c := f q.1))
      fun x hx => (antitone h) hq (hZ ⟨h1.le.trans hx.1, hx.2⟩) hx.1
    simpa [mul_comm] using this
  have a3 := intervalIntegral.integral_add_adjacent_intervals (μ := volume) (f := f)
    (a := p.1) (b := q.1) (c := r.1) hi hi
  rw [binLoss, binLoss, height, height, hpq, ← a3]
  set I₁ := ∫ x in p.1..q.1, f x
  set I₂ := ∫ x in q.1..r.1, f x
  have hc : (0 : ℝ) < (r.2 : ℝ) - q.2 := sub_pos.2 (Nat.cast_lt.2 hqr)
  set c : ℝ := (r.2 : ℝ) - q.2
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have d1 : 0 < q.1 - p.1 := sub_pos.2 h1
  have d2 : 0 < r.1 - q.1 := sub_pos.2 h2
  have d3 : 0 < r.1 - p.1 := by linarith
  have e1 : (c / (n * (r.1 - q.1))) ^ 2 * (r.1 - q.1) - 2 * (c / (n * (r.1 - q.1))) * I₂ -
      ((c / (n * (r.1 - p.1))) ^ 2 * (r.1 - p.1) - 2 * (c / (n * (r.1 - p.1))) * (I₁ + I₂)) =
      c / (n * (r.1 - q.1) * (r.1 - p.1)) *
        (c / n * (q.1 - p.1) + 2 * (I₁ * (r.1 - q.1) - I₂ * (q.1 - p.1))) := by
    field_simp
    ring
  have e2 : 0 ≤ I₁ * (r.1 - q.1) - I₂ * (q.1 - p.1) := by nlinarith
  have : 0 < c / (n * (r.1 - q.1) * (r.1 - p.1)) *
      (c / n * (q.1 - p.1) + 2 * (I₁ * (r.1 - q.1) - I₂ * (q.1 - p.1))) := by positivity
  linarith

/-- **Empty bins are only at the far end.** -/
theorem _root_.TameBins.Last.noEmpty : NoEmpty := by
  intro k f R D n X u v p q r hN hf hD hs hp hr hqr
  obtain ⟨-, h1, h2, h3, h4, h5⟩ := Gap.isCore_iff.1 hs.1
  have h0 := List.isChain_append.1 h1
  have hc := List.isChain_cons_cons.1 h0.2.1
  have hc' := List.isChain_cons_cons.1 hc.2
  have hn : 0 < n := by have := (h5 r (by simp)).2.trans (FreeCuts.upto_le X _); omega
  refine lt_of_le_of_ne hc.1.2 fun hpq => ?_
  have hcore : Gap.IsCore D X (u ++ p :: r :: v) := by
    refine Gap.isCore_iff.2 ⟨by simp, List.isChain_append.2 ⟨h0.1, List.isChain_cons_cons.2
      ⟨⟨hc.1.1.trans hc'.1.1, hc.1.2.trans hc'.1.2⟩, hc'.2⟩, by simpa using h0.2.2⟩, fun z hz => ?_,
      fun z hz => h3 z ?_, fun z hz => h4 z ?_, fun z hz => h5 z ?_⟩
    · exact h2 z (by cases u <;> simpa using hz)
    · simpa using hz
    all_goals
      simp only [List.mem_append, List.mem_cons] at hz ⊢; tauto
  have h6 := hs.2 _ hcore
  rw [FreeCuts.loss_insert, FreeCuts.binLoss_empty hpq] at h6
  have := binLoss_longer hN hf hn hp hr hc.1.1 hc'.1.1 hpq hqr
  linarith

end TameBins.Last.Types
