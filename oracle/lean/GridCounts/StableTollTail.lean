module
public import GridCounts.StableTollSpan
public import GridCounts.StablePinTail
import Mathlib.Tactic

/-! # The part of the upper tail that persists at earlier knots

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
The two signs may choose different returns and prefix endpoints. Decreasing either
toll changes the truncated charge by at most the decrease itself.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

def tollTail (S : Set ℝ) (l r : ℝ) (W : ℝ → ℝ) (D C : ℝ)
    (x : ℕ → ℝ) (j : ℕ) (v H : ℝ) :=
  let A := widePins D x j
  let P := widePins C x j
  let M := fun w z => tollSpan S l P x j (fee W id w) z (pinNext A r z)
  ∑ z ∈ A, max 0 (M (-v) z + M v z - H)

variable {S : Set ℝ} {l r : ℝ} {x : ℕ → ℝ} {j : ℕ}

theorem widePins_via (D : ℝ) (x : ℕ → ℝ) (j : ℕ) : viaSites (widePins D x j) x j :=
  pinsWide_iff.mp (show pinsWide D x j x j from fun i hi _ => ⟨⟨i,hi.le,rfl⟩,⟨i+1,hi,rfl⟩⟩)

theorem Route.tollPrefix_end (hx : Route S l r x j) (W : ℝ → ℝ) (C v : ℝ) :
    tollPrefix S l (widePins C x j) (fee W id v) r = pinValue S l r W C x j v := by
  have he : viaSites (widePins C x j) = pinsWide C x j := by
    funext y m
    exact propext pinsWide_iff.symm
  unfold tollPrefix
  rw [filter_true_of_mem (fun z hz => (hx.pin_sites C z hz).2.2),he]
  rfl

theorem tollTail_le (S : Set ℝ) (l r : ℝ) (W : ℝ → ℝ) (D C : ℝ)
    (x : ℕ → ℝ) (j : ℕ) (v H : ℝ) :
    tollTail S l r W D C x j v H ≤ pinTail S l r W D x j v H := by
  exact sum_le_sum fun _ _ => max_le_max le_rfl
    (sub_le_sub (add_le_add tollSpan_le tollSpan_le) le_rfl)

theorem Route.tollTail_error (hx : Route S l r x j) (hs : (S ∩ Icc l r).Finite)
    (W : ℝ → ℝ) (D C v H : ℝ) :
    pinTail S l r W D x j v H - tollTail S l r W D C x j v H ≤
      3 * (2 * pathCost (fee W id 0) x 0 j -
        (pinValue S l r W C x j (-v) + pinValue S l r W C x j v)) := by
  let A := widePins D x j
  let P := widePins C x j
  let Q := fun w z => pinToll S l z (pinNext A r z) (fee W id w)
  let M := fun w z => tollSpan S l P x j (fee W id w) z (pinNext A r z)
  have h (w : ℝ) : (∑ z ∈ A, (Q w z - M w z)) ≤
      3 * (pathCost (fee W id 0) x 0 j + j*w - pinValue S l r W C x j w) := by
    have h₁ := hx.toll_span_sum hs (widePins_via C x j) (widePins_via D x j) (fee W id w)
    rw [hx.tollPrefix_end,fee_path_price] at h₁
    exact h₁
  apply le_trans _ ((add_le_add (h (-v)) (h v)).trans_eq (by ring))
  change (∑ z ∈ A, max 0 (Q (-v) z + Q v z - H)) -
    (∑ z ∈ A, max 0 (M (-v) z + M v z - H)) ≤ _
  rw [← sum_sub_distrib,← sum_add_distrib]
  refine sum_le_sum fun z _ => sub_le_iff_le_add.mpr (max_le ?_ ?_)
  · have hm (w : ℝ) : M w z ≤ Q w z := tollSpan_le
    exact add_nonneg (add_nonneg (sub_nonneg.mpr (hm _)) (sub_nonneg.mpr (hm _)))
      (le_max_left _ _)
  · linarith only [le_max_right 0 (M (-v) z + M v z - H)]

end OracleCount.GridCone
