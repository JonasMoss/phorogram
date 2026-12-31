import SmallClaims.Shift
import SmallClaims.FixedCuts
import SmallClaims.EmptyBin
import SmallClaims.Prices
import SmallClaims.Curve
import SmallClaims.ManyBins
import SmallClaims.WidthLoss
import SmallClaims.MenuCount
import SmallClaims.AicEmpty
import SmallClaims.TwoDerivs
import SmallClaims.PriceCount
import SmallClaims.UsedPlaces
import AttainmentExample
import ClosePair.Pair
import Mathlib.Tactic

/-! Audit of short claims in the entries: a constant added to a pilot, the gap with fixed cuts,
the likelihood loss with an empty bin and at the AIC choice, the two ends of the curve E(r), the limit on the number of
bins, the numbers t₂ and t₄ for prices, the loss at a width and a price for a line, the size of
nearly best menus, a bounded second derivative for equal bins, the number of bins at a price per bin, and the share
of places that are used on a coarse grid. `AllCutsCheck.lean` has greedy
splitting with all cuts on offer. Run with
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
#print axioms aic_kl_top
#print axioms aic_exists
#print axioms classical_eq
#print axioms price_two
#print axioms price_four
#print axioms curve_bounds
#print axioms curve_start
#print axioms curve_end
#print axioms enough_bins
#print axioms width_loss
#print axioms menu_count
#print axioms even_menu_near
#print axioms unit_of_second
#print axioms unit_of_lipschitz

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

/-- For 1/2 + x and every n ≥ 2 a choice of AIC exists, and its raw likelihood loss has mean ∞. -/
example {n : ℕ} (hn : 2 ≤ n) : ∃ p : (Fin n → ℝ) → ℕ,
    (∀ᵐ X ∂RegularSecond.sampleLaw RegularSecond.AIC.LogScore.ramp n,
      RegularSecond.AIC.Wins (@RegularSecond.AIC.LogScore.classical) X (p X)) ∧
    (∫⁻ X, InformationTheory.klDiv (RegularSecond.Upper.dlaw RegularSecond.AIC.LogScore.ramp)
      (RegularSecond.Upper.dlaw (RegularSecond.hist (1/(p X:ℝ)) 0 X))
      ∂RegularSecond.sampleLaw RegularSecond.AIC.LogScore.ramp n) = ∞ := by
  have hf := RegularSecond.AIC.LogScore.ramp_density.toUnitH1
  obtain ⟨p, hp⟩ := aic_exists hf (by omega : 0 < n)
  exact ⟨p, hp, aic_kl_top hf (fun x hx => one_half_pos.trans_le
    (RegularSecond.AIC.LogScore.ramp_low x hx)) hn hp⟩

/-- For 1/2 + x: at most K bins with K a large multiple of n^(2/3) is no restriction. -/
example : ∀ᵐ ω ∂AlmostSure.seqLaw density, ∀ᶠ n : ℕ in Filter.atTop, ∀ K : ℕ,
    (2 * (SharpCount.countC * ∫ x in (0:ℝ)..1, (density x * |deriv density x|)^(1/3:ℝ)) + 1) *
      (n:ℝ)^(2/3:ℝ) ≤ K →
    Budget.budgetLoss density (AlmostSure.first n ω) K = oracleLoss density (AlmostSure.first n ω) :=
  enough_bins density_h1 one_pos

/-- One bin per natural length costs between 1/12 and 13/12. -/
example : ENNReal.ofReal (1/12) ≤ EdgePlaces.freeE 1 ∧ EdgePlaces.freeE 1 ≤ ENNReal.ofReal (13/12) := by
  have h := curve_bounds one_pos
  norm_num at h ⊢
  exact h

/-- Exact fits with bins of width 2 or more at price 1 meet the hypothesis of `width_loss`. -/
example {L : ℝ} (hL : 2 ≤ L) (W : Penalised.Local.Path) :
    ∃ l, BestWidth.NearBest 0 L W 2 1 l := by
  obtain ⟨l, h1, h2⟩ := BestWidth.best_attained' (by norm_num : (0:ℝ) < 2) hL 1 0 W
  exact ⟨l, h1, fun k hk => by
    rw [h2, add_zero]; exact BestWidth.best_le (by norm_num) hL 1 0 W hk⟩

/-- The density 6x(1-x) has second derivative -12, so it satisfies (A) and (S). -/
example : RegularSecond.UnitDensity ((Icc (0:ℝ) 1).indicator fun x => 6*x*(1-x)) fun x => 6-12*x := by
  have e : EqOn ((Icc (0:ℝ) 1).indicator fun x => 6*x*(1-x)) (fun x => 6*x*(1-x)) (Icc 0 1) :=
    fun x hx => indicator_of_mem hx _
  refine unit_of_second (f'' := fun _ => -12) (K := 12) (fun x hx => indicator_of_notMem hx _)
    (indicator_nonneg fun x hx => mul_nonneg (by linarith [hx.1]) (by linarith [hx.2])) ?_
    (fun x hx => ?_) (fun x _ => ?_) (fun _ _ => by norm_num) ⟨0, by simp, by simp⟩
  · rw [intervalIntegral.integral_congr (g := fun x => 6*x-6*x^2) fun x hx => by
      rw [uIcc_of_le zero_le_one] at hx; rw [e hx]; ring]
    rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, integral_id, integral_pow]
    norm_num
  · have h : HasDerivAt (fun x : ℝ => 6*x*(1-x)) (6-12*x) x := by
      have := ((hasDerivAt_id x).const_mul 6).mul ((hasDerivAt_id x).const_sub 1)
      refine this.congr_deriv ?_
      simp only [id]; ring
    exact h.hasDerivWithinAt.congr e (e hx)
  · have := ((hasDerivAt_id x).const_mul 12).const_sub 6
    exact (this.congr_deriv (by norm_num)).hasDerivWithinAt

#print axioms rate_close
#print axioms price_count
#print axioms price_count_deriv
#print axioms price_corners
#print axioms price_count_small
#print axioms share_order
#print axioms psi_order

/-- Every price s > 0 outside a countable set meets the hypotheses, for a Brownian motion that
exists. Partitions within 1 of the least cost are nearly best, and there are such partitions. -/
example : ∃ N : Set ℝ, N.Countable ∧ ∀ s, 0 < s → s ∉ N → ∀ ε > 0, ∃ G : ℝ → _ → ℝ, ∀ᶠ L in Filter.atTop,
    ∫ ω, G L ω ∂PseudoRegular.preLaw ≤ ε ∧ ∀ ω, ∃ B, AlmostSure.PartOn 0 L B ∧
      |B.card/L - deriv Budget.priceP s| ≤ G L ω := by
  refine ⟨_, price_corners, fun s hs hN ε hε => ?_⟩
  have hd : DifferentiableAt ℝ Budget.priceP s := by
    by_contra h; exact hN ⟨hs, h⟩
  obtain ⟨G, hG⟩ := price_count_deriv PseudoRegular.canonical_brownian hs hd.hasDerivAt
    (δ := fun _ => 1) (tendsto_const_nhds.div_atTop Filter.tendsto_id) hε
  refine ⟨G, ?_⟩
  filter_upwards [hG, Filter.eventually_ge_atTop 0] with L ⟨_, h1, h2⟩ hL
  refine ⟨h1, fun ω => ?_⟩
  obtain ⟨B, hB, hb⟩ := PseudoRegular.pathBest_approx false s _ hL one_pos
  exact ⟨B, hB, h2 ω B hB hb.le⟩
