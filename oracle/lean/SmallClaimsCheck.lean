import SmallClaims.Shift
import SmallClaims.FixedCuts
import SmallClaims.EmptyBin
import SmallClaims.Prices
import AttainmentExample
import ClosePair.Pair
import Mathlib.Tactic

/-! Audit of four short claims in the entries: a constant added to a pilot, the gap with fixed cuts,
the likelihood loss with an empty bin, and the numbers t₂ and t₄ for prices. Run with
`lake env lean oracle/lean/SmallClaimsCheck.lean`. The examples use the density 1/2 + x. -/

open MeasureTheory Set
open OracleCount OracleCount.SmallClaims OracleCount.GeneralPilot
open scoped ENNReal
noncomputable section

#print axioms near_shift
#print axioms shift_exact
#print axioms FactorFour.FixedCuts.gap_fixed
#print axioms FactorFour.FixedCuts.gap_value
#print axioms FactorFour.FixedCuts.aic_mean
#print axioms mean_kl_top
#print axioms price_two
#print axioms price_four

theorem ramp_pos : ∀ x ∈ Icc (0:ℝ) 1, 0 < density x := fun x hx => by
  unfold density; linarith [hx.1]

/-- The pilot 100 + 1/2 + x gives the oracle loss for 1/2 + x, at almost every sample. -/
example {n : ℕ} (hn : 0 < n) {X : Fin n → ℝ} (hX : ∀ i, X i ∈ Ico (0:ℝ) 1) {B : Bins}
    (hB : PilotNear (fun x => density x + 100) X B 0) : histLoss density X B = oracleLoss density X :=
  (shift_exact density_h1 hn hX 100 hB).1

/-- The cuts 0, 1/2, 1. -/
def half : Fin 3 → ℝ := ![0, 1/2, 1]

theorem half_cuts : half ∈ FactorFour.Cuts 2 (1/2) := by
  refine ⟨rfl, rfl, fun i => ?_⟩
  fin_cases i <;> norm_num [half]

/-- For 1/2 + x and the cut 1/2 the gap is 15/8 divided by n. -/
example {n : ℕ} (hn : 0 < n) :
    FactorFour.meanGap (n := n) ClosePair.line (fun _ => half) = 15/8/n := by
  rw [FactorFour.FixedCuts.gap_value ClosePair.line_density (by norm_num : (0:ℝ) < 1/2) half_cuts hn]
  have hi (a b : ℝ) : ∫ x in a..b, ClosePair.line x = (b-a)/2 + (b^2-a^2)/2 := by
    unfold ClosePair.line
    rw [intervalIntegral.integral_add (by simp) (by simp), integral_id]; simp; ring
  simp only [Fin.sum_univ_two, FactorFour.mass, FactorFour.width, hi]
  norm_num [half]
  ring

/-- Without mixing the best split of [0,1] at 1/2 has infinite mean likelihood loss for 1/2 + x. -/
example (n : ℕ) : (∫⁻ X, InformationTheory.klDiv (densLaw density)
    (densLaw (histogram X {(0,1/2), (1/2,1)})) ∂sampleLaw density n) = ∞ := by
  refine mean_kl_top (w := 1/2) (E := fun _ => {(0,1/2), (1/2,1)}) density_h1 ramp_pos (by norm_num)
    (ae_of_all _ fun X => ⟨?_, ?_, ?_⟩)
  · have := (unit_partition (G := 1) (by decide)).free.split (l := 0) (r := 1) (x := 1/2) (by simp)
      (by norm_num) (by norm_num) trivial
    simpa [splitBin] using this
  · intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl <;> norm_num
  · rw [Finset.card_pair (by simp)]
