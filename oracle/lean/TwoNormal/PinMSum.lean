module

public import TwoNormal.PinMSplit
import Mathlib.Tactic

/-!
# `pinNo` as a sum of two numbers of crossings

`pinNo_eq`: almost surely `pinNo` is the sum of the numbers of crossings of one line on each side of
the zone. On a side with `k` observations the line ends at the height `k` above its start if the
lines go through the data at the zone, and at the height `m (1/2 - reach)` otherwise.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
@[expose] public section
namespace TwoNormal
open CantorBins
open OracleCount (iidLaw inside sub mem_inside)
open TameBins.FlatPiece (uniformLaw ups line lam ups_le Restricts)
open FreeCuts (below)

variable {n m k : ℕ} {p : ℝ}

/-- The number of observations to the left of the zone. -/
def noL (n : ℕ) (p : ℝ) (Y : Fin m → ℝ) : ℕ := (inside Y (Ico 0 (1 / 2 - reach n p))).card

/-- The number of observations to the right of the zone. -/
def noR (n : ℕ) (p : ℝ) (Y : Fin m → ℝ) : ℕ := (inside Y (Ico (1 / 2 + reach n p) 1)).card

/-- The mean number of observations on one side. -/
def side (n : ℕ) (p : ℝ) (m : ℕ) : ℝ := m * (1 / 2 - reach n p)

open Classical in
/-- The rise of the line on a side with `k` observations. -/
def sideRise (n : ℕ) (p : ℝ) (Y : Fin m → ℝ) (k : ℕ) : ℝ :=
  if 4 * tilt n p Y ^ 2 < relief n p Y then k else side n p m

theorem flat_ac (n : ℕ) (p : ℝ) : flatLaw n p ≪ volume :=
  (withDensity_absolutelyContinuous _ _).trans uniform_ac

/-- What holds almost surely for the sample. -/
structure Plain (n : ℕ) (p : ℝ) (Y : Fin m → ℝ) : Prop where
  mem : ∀ i, Y i ∈ Ico (0 : ℝ) 1
  zero : ∀ i, Y i ≠ 0
  left : ∀ i, Y i ≠ 1 / 2 - reach n p
  right : ∀ i, Y i ≠ 1 / 2 + reach n p

theorem ae_plain (h : Zoned n p) (m : ℕ) : ∀ᵐ Y ∂iidLaw (flatLaw n p) m, Plain n p Y := by
  have := flatLaw_prob h
  have h1 : ∀ᵐ Y ∂iidLaw (flatLaw n p) m, ∀ i, Y i ∈ Ico (0 : ℝ) 1 :=
    ae_all_iff.2 fun i => (measurePreserving_eval (fun _ : Fin m => flatLaw n p)
      i).quasiMeasurePreserving.ae (flat_ae n p)
  filter_upwards [h1, ae_avoid (flat_ac n p) (S := {0, 1 / 2 - reach n p, 1 / 2 + reach n p})
    (by simp) m] with Y h1 h2
  exact ⟨h1, fun i e => h2 i (by simp [e]), fun i e => h2 i (by simp [e]),
    fun i e => h2 i (by simp [e])⟩

variable {Y : Fin m → ℝ}

theorem Plain.below_zero (hY : Plain n p Y) : below Y 0 = 0 := by
  rw [below, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact fun i _ => not_lt.2 (hY.mem i).1

theorem Plain.below_one (hY : Plain n p Y) : below Y 1 = m := by
  rw [below, Finset.filter_true_of_mem fun i _ => (hY.mem i).2]; simp

theorem Plain.below_left (hY : Plain n p Y) : below Y (1 / 2 - reach n p) = noL n p Y := by
  rw [below, noL]; congr 1; ext i
  simp [mem_inside, (hY.mem i).1]

theorem Plain.below_right (hY : Plain n p Y) :
    (below Y (1 / 2 + reach n p) : ℝ) = m - noR n p Y := by
  have e : noR n p Y = (Finset.univ.filter fun i => ¬ Y i < 1 / 2 + reach n p).card := by
    rw [noR]; congr 1; ext i
    simp [mem_inside, (hY.mem i).2]
  have : below Y (1 / 2 + reach n p) + noR n p Y = m := by
    rw [below, e, Finset.card_filter_add_card_filter_not]; simp
  rw [eq_sub_iff_add_eq]; exact_mod_cast this

/-- **The number of bins as a sum.** -/
theorem pinNo_eq (h : Zoned n p) (hY : Plain n p Y) : pinNo n p Y =
    ups (line 0 (sideRise n p Y (noL n p Y))) (cut 0 (1 / 2 - reach n p) Y) (Ioc 0 1) +
    ups (line (noR n p Y - sideRise n p Y (noR n p Y)) (sideRise n p Y (noR n p Y)))
      (cut (1 / 2 + reach n p) 1 Y) (Ioc 0 1) := by
  have h1 := h.half
  have h2 := h.reach_pos
  have w0 : 1 / 2 - reach n p ≠ 0 := by linarith
  have key (x t : ℝ) : x / (1 / 2 - reach n p) * ((1 / 2 - reach n p) * t) = x * t := by
    rw [← mul_assoc, div_mul_cancel₀ _ w0]
  have hl := ups_cut (a := 0) (b := 1 / 2 - reach n p) (by linarith) hY.zero hY.left
  have hr := ups_cut (a := 1 / 2 + reach n p) (b := 1) (by linarith) hY.right
    fun i => (hY.mem i).2.ne
  have b0 := hY.below_zero
  have b1 := hY.below_one
  have bl := hY.below_left
  have br := hY.below_right
  unfold pinNo sideRise
  split_ifs
  · unfold sides
    rw [hl, hr]
    congr 2 <;> funext t <;> simp only [lam, line, b0, b1, bl, br]
    · push_cast; linear_combination key (noL n p Y) t
    · linear_combination key (noR n p Y) t
  · unfold sides
    rw [hl, hr]
    congr 2 <;> funext t <;> simp only [lam, line, b0, b1, br, side] <;> push_cast <;> ring

end TwoNormal
