module
public import GridCounts.StableReversePack
import Mathlib.Tactic

/-! # Counting knots with a minimum incoming width

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Each cell contains at most C selected knots when its length is at most C times the minimum width.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {a D s z : ℝ} {S : Set ℝ} {x : ℕ → ℝ} {j C : ℕ}

theorem cell_floor (hD : 0 < D) (ha : a ≤ z) :
    a+⌊(z-a)/D⌋₊*D ≤ z ∧ z < a+⌊(z-a)/D⌋₊*D+D := by
  have hl := (le_div_iff₀ hD).mp (Nat.floor_le (div_nonneg (sub_nonneg.mpr ha) hD.le))
  have hr := (div_lt_iff₀ hD).mp (Nat.lt_floor_add_one ((z-a)/D))
  constructor <;> linarith only [hl,hr]

theorem Route.pack_cells {l b : ℝ} (hx : Route S l b x j) (hs : 0 < s) (hC : D ≤ C*s)
    (I : Finset ℕ) (f : ℕ → ℕ) (A : ℕ → ℝ)
    (hI : ∀ i ∈ I, i < j ∧ s ≤ x (i+1)-x i ∧
      A (f i) ≤ x (i+1) ∧ x (i+1) < A (f i)+D) :
    I.card ≤ C * (I.image f).card := by
  have h (k : ℕ) (_ : k ∈ I.image f) : (I.filter fun i => f i = k).card ≤ C := by
    refine hx.reverse_pack hs (A k) _ ?_
    intro i hi
    obtain ⟨hmem,rfl⟩ := mem_filter.mp hi
    obtain ⟨hj,hw,hl,hr⟩ := hI i hmem
    exact ⟨hj,hw,hl,hr.trans_le (by gcongr)⟩
  have he := sum_le_sum h
  rw [← card_eq_sum_card_image, sum_const, smul_eq_mul, mul_comm] at he
  exact he

end OracleCount.GridCone
