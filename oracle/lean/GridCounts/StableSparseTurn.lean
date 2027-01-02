module
public import GridCounts.StableVariationSecant
public import GridCounts.StableRimPool
import Mathlib.Tactic

/-! # Turns after retaining a subset of optimal knots

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
The changes of slope between the adjacent edges of two blocks and their endpoint secants telescope between the outermost midpoints.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {S T : Set ℝ} {W : ℝ → ℝ} {x y : ℕ → ℝ} {j m a b c : ℕ} {l r : ℝ}

theorem Route.sparse_turn (hx : Route S l r x j) (hb : BestPath T (fee W id 0) x j)
    (hab : a < b) (hbc : b < c) (hc : c ≤ j) :
    |edgeTurn W (x a) (x b) (x c)| ≤ x c-x a := by
  let f (n : ℕ) := (x n+x (n+1))/2
  have ht (n : ℕ) (hn : n+2 ≤ j) :
      |edgeTurn W (x n) (x (n+1)) (x (n+2))| ≤ f (n+1)-f n := by
    refine (hb.turn_le_avg hn).trans_eq ?_
    unfold f
    ring
  have hs {p q i : ℕ} (hq : q ≤ j) (hp : p < q) (hi : i ∈ Ico p q) :
      |edgeSlope W (x i) (x (i+1))-edgeSlope W (x p) (x q)| ≤ f (q-1)-f p := by
    refine (hx.edgeSlope_secant hq hi W).trans ?_
    rw [← sum_Ico_sub f (show p ≤ q-1 by omega)]
    exact sum_le_sum fun n hn => ht n (by have := (mem_Ico.mp hn).2; omega)
  have h₁ := hs (hbc.le.trans hc) hab (mem_Ico.mpr (by omega : a ≤ b-1 ∧ b-1 < b))
  have h₂ := hs hc hbc (mem_Ico.mpr ⟨le_rfl,hbc⟩)
  have h₃ := ht (b-1) (by omega)
  unfold edgeTurn at h₃ ⊢
  rw [show b-1+2=b+1 by omega,show b-1+1=b by omega] at h₃
  rw [show b-1+1=b by omega] at h₁
  have h₄ : f (c-1) - f a ≤ x c-x a := by
    have h := hx.inc (c-1) (by omega)
    unfold f
    rw [show c-1+1=c by omega] at h ⊢
    linarith only [h,hx.inc a (by omega)]
  rw [abs_le] at h₁ h₂ h₃ ⊢
  constructor <;> linarith only [h₁,h₂,h₃,h₄]

theorem Route.sparse_subturn (hx : Route S l r x j) (hb : BestPath T (fee W id 0) x j)
    (hy : Route S l r y m) (hxy : ∀ i ≤ m, y i ∈ x '' Set.Iic j) (i : ℕ) (hi : i+2 ≤ m) :
    |edgeTurn W (y i) (y (i+1)) (y (i+2))| ≤ y (i+2)-y i := by
  have h₁ := hy.inc i (by omega)
  have h₂ := hy.inc (i+1) hi
  obtain ⟨a,ha,ea⟩ := hxy i (by omega)
  obtain ⟨b,hb',eb⟩ := hxy (i+1) (by omega)
  obtain ⟨c,hc,ec⟩ := hxy (i+2) hi
  rw [← ea,← eb] at h₁
  rw [← eb,← ec] at h₂
  rw [← ea,← eb,← ec]
  exact hx.sparse_turn hb ((hx.mono.lt_iff_lt ha hb').mp h₁) ((hx.mono.lt_iff_lt hb' hc).mp h₂) hc

end OracleCount.GridCone
