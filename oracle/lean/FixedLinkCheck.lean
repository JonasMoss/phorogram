import FixedLink.BestLoss
import FixedLink.Linear
import FixedLink.Hindsight
import FixedLink.FlatLoss

/-! Audit for oracle/entries/fixed-bins.md, sections "Where a target cuts" and "The link to many bins". Run with
`lake env lean oracle/lean/FixedLinkCheck.lean`. The examples use the density 1/2 + x. -/

open MeasureTheory ProbabilityTheory Filter Set
open OracleCount OracleCount.GeneralPilot OracleCount.FactorFour OracleCount.FactorFour.FixedLink
open OracleCount.HistogramAIC.Linear (Pair law)
open scoped Topology
noncomputable section

/-! The definitions, written out. -/
example (b : ℝ) (k : ℕ) (p : Paths k) (u : Fin (k+1) → ℝ) : cutPath b k p u =
    ∑ j, √(line b (even k j)) * B (p j) (u j) -
      |b|/8 * ∑ i : Fin k, (u i.succ - u i.castSucc)^2 := rfl
example (f : ℝ → ℝ) (n : ℕ) (x : ℝ) :
    natLen f n x = 1 / (((deriv f x)^2 / f x)^(1/3:ℝ) * (n:ℝ)^(1/3:ℝ)) := rfl
example (f : ℝ → ℝ) (K : ℕ) : bestLoss f K =
    ⨅ B : {B : Bins // FreePartition B ∧ B.card ≤ K}, stepLoss f B (mean f) := rfl

/-! The hypotheses hold for 1/2 + x, which has slope b = 1. -/
example (x : ℝ) : line 1 x = 1/2 + x := by unfold line; ring
example : ∃ V, Spot V := let ⟨V, h1, h2⟩ := exists_spot; ⟨V, h1, h2⟩
example : ∃ (V : Pair → ℝ) (T : ∀ n, (Fin n → ℝ) → Fin 3 → ℝ), Spot V ∧
    haveI := (line_dens (b := 1) (by norm_num)).prob
    TendstoInDistribution (fun (n : ℕ) X => (T n X 1 - 1/2) / natLen (line 1) n (1/2)) atTop V
      (fun n => sampleLaw (line 1) n) law := by
  obtain ⟨V, h1, h2⟩ := exists_spot
  have hb : BestCuts (line 1) 2 (1/10) (even 2) := by
    rw [line_tilt]; exact half_best'
  choose T hT using fun n : ℕ => exists_fits (k := 2) (by norm_num : (0:ℝ) < 1/10) hb.mem n
    (show (0:ℝ) < 1/((n:ℝ)+1) by positivity)
  exact ⟨V, T, ⟨h1, h2⟩, two_bins ⟨h1, h2⟩ one_ne_zero (by norm_num) (by norm_num) (by norm_num)
    tolerance hT⟩
where half_best' : BestCuts (tilt (1/2)) 2 (1/10) (even 2) :=
  tilt_best (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
/-- For 1/2 + x the limit of K² times the least loss is 1/12. -/
example : Tendsto (fun K : ℕ => (K:ℝ)^2 * bestLoss (line 1) K) atTop (𝓝 (1/12)) := by
  have h := best_loss_limit (line_dens (b := 1) (by norm_num)).h1
  simpa [line_deriv] using h

/-! What a best choice of cuts means. Bins may be empty. -/
example {k : ℕ} (f : ℝ → ℝ) (t : Fin (k+1) → ℝ) : SquareBest f t ↔ t ∈ Cuts k 0 ∧
    ∀ u ∈ Cuts k 0, loss f (average f t) ≤ loss f (average f u) := Iff.rfl
example {k : ℕ} (f : ℝ → ℝ) (t : Fin (k+1) → ℝ) : LogBest f t ↔ t ∈ Cuts k 0 ∧
    ∀ u ∈ Cuts k 0, kl f (average f t) ≤ kl f (average f u) := Iff.rfl
/-- For 1/2 + x a best choice of three cuts satisfies the equation at the first inner cut. -/
example : ∃ t : Fin 4 → ℝ, SquareBest (line 1) t ∧ (∀ i : Fin 3, t i.castSucc < t i.succ) ∧
    line 1 (t 1) = (height (line 1) t 0 + height (line 1) t 1) / 2 := by
  have h := (line_dens (b := 1) (by norm_num)).h1
  have hne : ∃ x ∈ Icc (0:ℝ) 1, ∃ y ∈ Icc (0:ℝ) 1, line 1 x ≠ line 1 y :=
    ⟨0, by norm_num, 1, by norm_num, by norm_num [line]⟩
  obtain ⟨t, ht⟩ := exists_square (k := 3) h (by norm_num)
  obtain ⟨h1, h2⟩ := square_cuts h hne ht
  exact ⟨t, ht, h1, (h2 0 1 rfl).2⟩
example : ∃ t : Fin 4 → ℝ, LogBest (line 1) t :=
  exists_log (line_dens (b := 1) (by norm_num)).h1 (by norm_num)

#print axioms best_loss_limit
#print axioms bestLoss_le
#print axioms fixed_loss
#print axioms hindsight
#print axioms exists_spot
#print axioms linear_cuts
#print axioms one_cut
#print axioms two_bins
#print axioms square_cuts
#print axioms log_cuts
#print axioms exists_square
#print axioms exists_log
#print axioms bestLoss_eq
#print axioms hindsight_cuts
#print axioms square_flat
#print axioms log_flat
