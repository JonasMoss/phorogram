module

public import TwoNormal.PinMMean
import Mathlib.Tactic

/-!
# The moments of `pinNo` for given numbers in the three parts

`pinNo` is the sum of `leftNo` and `rightNo`, the crossings on both sides of the zone
(`pinNo_sides`). `left_mom` and `right_mom` give their means over the places on their own side. The
file `PinMAvg` puts them together.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
@[expose] public section
namespace TwoNormal
open CantorBins
open OracleCount (iidLaw inside sub mem_inside)
open TameBins.FlatPiece (uniformLaw ups line ups_le Restricts)
open FreeCuts (below)

variable {n m k r : ℕ} {p : ℝ} {S : Set ℝ}

/-- The lines go through the data at the zone. -/
def Pinned (n : ℕ) (p : ℝ) (Y : Fin m → ℝ) : Prop := 4 * tilt n p Y ^ 2 < relief n p Y

/-- The places right of the zone. -/
def rightSide (n : ℕ) (p : ℝ) : Set ℝ := Ico (1 / 2 + reach n p) 1

/-- The number of observations in the zone. -/
def noZ (n : ℕ) (p : ℝ) (Y : Fin m → ℝ) : ℕ := (inside Y (zone n p)).card

theorem off_card {S T : Set ℝ} (h : Disjoint S T) :
    Off S fun Y : Fin m → ℝ => (inside Y T).card := fun X Y h1 h2 => by
  simp only
  congr 1; ext i
  by_cases hi : i ∈ inside X S
  · have hi' := h1 ▸ hi
    simp only [mem_inside] at hi hi' ⊢
    exact ⟨fun h3 => (disjoint_left.1 h hi h3).elim, fun h3 => (disjoint_left.1 h hi' h3).elim⟩
  · simp only [mem_inside, h2 i hi]

theorem off_self : Off S fun Y : Fin m → ℝ => (inside Y S).card := fun X Y h1 _ => by
  simp only [h1]

/-- The count at a place that is not inside of `S`. -/
theorem off_below {t : ℝ} (h : (∀ x ∈ S, x < t) ∨ ∀ x ∈ S, t ≤ x) :
    Off S fun Y : Fin m → ℝ => below Y t := fun X Y h1 h2 => by
  simp only [below]
  congr 1; ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hi : i ∈ inside X S
  · have hi' := h1 ▸ hi
    rw [mem_inside] at hi hi'
    rcases h with h | h
    · exact iff_of_true (h _ hi) (h _ hi')
    · exact iff_of_false (not_lt.2 (h _ hi)) (not_lt.2 (h _ hi'))
  · rw [h2 i hi]

/-- A statistic of the data in `T` does not depend on the places in `S`. -/
theorem off_part {T : Set ℝ} (h : Disjoint S T) (u w : ℝ) {α : Type*}
    (G : ∀ k : ℕ, (Fin k → ℝ) → α) :
    Off S fun Y : Fin m → ℝ => G (inside Y T).card (sub u w (inside Y T) Y) := fun X Y h1 h2 => by
  have hT : inside X T = inside Y T := by
    ext i
    by_cases hi : i ∈ inside X S
    · have hi' := h1 ▸ hi
      simp only [mem_inside] at hi hi' ⊢
      exact ⟨fun h3 => (disjoint_left.1 h hi h3).elim, fun h3 => (disjoint_left.1 h hi' h3).elim⟩
    · simp only [mem_inside, h2 i hi]
  simp only
  rw [hT]
  congr 1; funext j
  have hj : (inside Y T).orderEmbOfFin rfl j ∈ inside Y T := Finset.orderEmbOfFin_mem _ rfl j
  simp only [sub]
  rw [h2 _ fun hi => disjoint_left.1 h (mem_inside.1 hi) (mem_inside.1 (by rw [hT]; exact hj))]

theorem off_relief (h : Zoned n p) (hS : Disjoint S (zone n p)) :
    Off S (relief n p : (Fin m → ℝ) → ℝ) := by
  rw [funext (relief_zone h)]
  exact off_part hS (foot p) (1 / p) fun k y => relief n 1 y

theorem off_pinned (h : Zoned n p) (hS : Disjoint S (zone n p))
    (h1 : (∀ x ∈ S, x < 1 / 2 - reach n p) ∨ ∀ x ∈ S, 1 / 2 - reach n p ≤ x) :
    Off S (Pinned n p : (Fin m → ℝ) → Prop) := fun X Y a b => by
  simp only [Pinned, tilt]
  rw [off_relief h hS X Y a b, show below X _ = below Y _ from off_below h1 X Y a b]

theorem measurable_pinned (n m : ℕ) (p : ℝ) : MeasurableSet {Y : Fin m → ℝ | Pinned n p Y} := by
  have h1 : Measurable fun Y : Fin m → ℝ => (below Y (1 / 2 - reach n p) : ℝ) :=
    (measurable_of_countable fun j : ℕ => (j : ℝ)).comp (measurable_below_at _)
  exact measurableSet_lt ((((h1.sub_const _).div_const _).pow_const 2).const_mul 4)
    (measurable_relief n p)

theorem adm_card {φ : ℕ → ℝ} {T : Set ℝ} (hT : MeasurableSet T)
    (h : Off S fun Y : Fin m → ℝ => (inside Y T).card) :
    Adm S fun Y : Fin m → ℝ => φ (inside Y T).card := by
  refine ⟨(measurable_of_countable φ).comp (measurable_card hT), fun X Y a b => ?_,
    ∑ k ∈ Finset.range (m + 1), |φ k|, fun Y => ?_⟩
  · simp only [show (inside X T).card = _ from h X Y a b]
  · exact Finset.single_le_sum (f := fun k => |φ k|) (fun k _ => abs_nonneg _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le (card_le Y T)))

/-! ### The two sides -/

/-- The crossings on the left. -/
def leftNo (n : ℕ) (p : ℝ) (r : ℕ) (Y : Fin m → ℝ) : ℝ := sideNo (leftSide n p) 0
  (1 / 2 - reach n p - 0) (fun _ _ => 0) (Pinned n p) (side n p m) r Y

/-- The crossings on the right. -/
def rightNo (n : ℕ) (p : ℝ) (r : ℕ) (Y : Fin m → ℝ) : ℝ := sideNo (rightSide n p)
  (1 / 2 + reach n p) (1 - (1 / 2 + reach n p)) (fun k c => k - c) (Pinned n p) (side n p m) r Y

theorem pinNo_sides (h : Zoned n p) {Y : Fin m → ℝ} (hY : Plain n p Y) :
    (pinNo n p Y : ℝ) = leftNo n p 1 Y + rightNo n p 1 Y := by
  rw [pinNo_eq h hY, leftNo, rightNo, sideNo, sideNo, upsPow, upsPow, pow_one, pow_one]
  push_cast; rfl

theorem mom_zero (hr : r ≠ 0) (d : ℝ) : mom r 0 d = 0 := by
  have (Y : Fin 0 → ℝ) : ups (line 0 d) Y (Ioc 0 1) = 0 := Nat.le_zero.1 (ups_le _ _ _)
  simp [mom, this, hr]

/-- The mean on the left. -/
theorem left_mom (n : ℕ) (p : ℝ) (r : ℕ) (Y : Fin m → ℝ) : sideMom (leftSide n p) (fun _ _ => 0)
    (Pinned n p) (side n p m) r Y = mom r (noL n p Y) (sideRise n p Y (noL n p Y)) := rfl

/-- The mean on the right, by the reflection. -/
theorem right_mom (h : Zoned n p) (hr : r ≠ 0) (Y : Fin m → ℝ) :
    sideMom (rightSide n p) (fun k c => k - c) (Pinned n p) (side n p m) r Y =
      mom r (noR n p Y) (sideRise n p Y (noR n p Y)) := by
  rcases Nat.eq_zero_or_pos (noR n p Y) with h0 | h0
  · rw [h0, mom_zero hr, sideMom, show (inside Y (rightSide n p)).card = 0 from h0]
    have (v) (Y : Fin 0 → ℝ) : ups v Y (Ioc 0 1) = 0 := Nat.le_zero.1 (ups_le _ _ _)
    simp [upsPow, this, hr]
  · refine mom_flip r (noR n p Y) ?_
    change sideRise n p Y (noR n p Y) ≠ 0
    unfold sideRise
    split_ifs
    · exact_mod_cast h0.ne'
    · have : 0 < m := h0.trans_le (card_le _ _)
      have := h.half
      unfold side
      have : (0 : ℝ) < m * (1 / 2 - reach n p) := mul_pos (by assumption_mod_cast) (by linarith)
      exact this.ne'

theorem left_restricts (h : Zoned n p) (m : ℕ) : Restricts m (flatLaw n p) uniformLaw
    (leftSide n p) 0 (1 / 2 - reach n p - 0) := by
  have := h.half
  have := h.reach_pos
  exact side_restricts h le_rfl (by linarith) (by linarith) (fun t ht => .inl ht.2) m

theorem right_restricts (h : Zoned n p) (m : ℕ) : Restricts m (flatLaw n p) uniformLaw
    (rightSide n p) (1 / 2 + reach n p) (1 - (1 / 2 + reach n p)) := by
  have := h.half
  have := h.reach_pos
  exact side_restricts h (by linarith) (by linarith) le_rfl (fun t ht => .inr ht.1) m

/-- The sideRise, as a function of the three numbers. -/
theorem rise_eq {Y : Fin m → ℝ} (hY : Plain n p Y) (k : ℕ) : sideRise n p Y k =
    if 4 * ((noL n p Y - side n p m) / √m) ^ 2 < relief n p Y then (k : ℝ) else side n p m := by
  classical
  unfold sideRise tilt side
  rw [hY.below_left]

theorem cards_add (h : Zoned n p) {Y : Fin m → ℝ} (hY : Plain n p Y) :
    noR n p Y = m - noL n p Y - noZ n p Y := by
  classical
  have h1 := below_inside (a := 1 / 2 - reach n p) (b := 1 / 2 + reach n p) (t := 1 / 2 + reach n p)
    (by linarith [h.reach_pos]) le_rfl Y
  have h2 : (inside Y (Ico (1 / 2 - reach n p) (1 / 2 + reach n p))).filter
      (fun i => Y i < 1 / 2 + reach n p) = inside Y (zone n p) := by
    ext i; simp only [Finset.mem_filter, mem_inside, zone, mem_Ico]; tauto
  rw [h2, hY.below_left] at h1
  have h3 := hY.below_right
  rw [h1, Nat.cast_add] at h3
  have h4 : noL n p Y + noZ n p Y + noR n p Y = m := by
    have : ((noL n p Y + noZ n p Y + noR n p Y : ℕ) : ℝ) = m := by
      push_cast; unfold noZ; linarith
    exact_mod_cast this
  omega

end TwoNormal
