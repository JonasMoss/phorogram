import Survey.Basic
import Greedy.RateTheorem
import Greedy.SafeRate
import Greedy.CubicShares
import Greedy.StuckLinear

/-! # Greedy splitting when the density is known

The main statements of oracle/entries/greedy.md, sections 1 and 3. Start with one bin or a few, and cut where the
true loss falls most. The model is in Greedy/StuckSample.lean and Greedy/RateTree.lean, and this file uses it
unchanged:

* `Cut X`: a place x, and the number k of observations sent to its left. An observation at x may go to either side.
* `GreedyStuck.loss f l cs r`: ∫ (H - f)² over the bin from l to r, cut at the places cs.
* `Greedy f pick`: in every bin of [0,1] the rule makes a cut that lowers the loss most, and stops if no cut lowers
  it. `treeLoss f pick`: the limit of the loss from the single bin [0,1] as splitting goes on.
* `Splitting f l r S P`: P 0 = S, and each later P m adds one cut that lowers the loss, or none. `finalLoss` is the
  limit of the loss. Greedy splitting is a case.

The statements about several starts are in `Survey/GreedyStarts.lean`. -/

open MeasureTheory Set Filter GreedySafe GreedyShares
open GreedyStuck hiding cutAt
open scoped Topology
noncomputable section
namespace Survey
variable {f : ℝ → ℝ} {n : ℕ}

/-- For cuts that send an observation at the cut to the right, the loss of a tree is the loss of the histogram on
the bins [a,b) between its cuts. -/
theorem greedy_loss (hf : Density f) (X : Sample n) {cs : List ℝ} (hcs : Increasing id 0 cs 1) :
    GreedyStuck.loss f (cutAt X 0) (cs.map (cutAt X)) (cutAt X 1) = loss f (hist X (chainBins 0 cs 1)) := by
  rw [loss_hist, loss_cutAt hf.h1 X hcs]

/-- **Greedy splitting from one bin has the usual rate.** Let the density be tame: continuous, with finitely many
pieces on which it is constant, or C¹ with a derivative that has no zero inside and behaves like a power at the
ends. There is C₁ such that the risk is at most C₁ n^(-2/3) for every n ≥ 1, for every greedy rule with a
measurable loss. The limit of n^(2/3) times the risk, if there is one, is at least C J. Every sample has a greedy
rule (`Survey/GreedyCheck.lean`). That one of them has a measurable loss is not proved. -/
theorem one_bin (h : Tame f) : ∃ C₁ : ℝ, 0 < C₁ ∧
    ∀ pick : ∀ n, ∀ X : Sample n, GreedyStuck.Rule (List.ofFn X),
      (∀ n, (∀ᵐ X ∂samples f n, Greedy f (pick n X)) ∧
        AEStronglyMeasurable (fun X => treeLoss f (pick n X)) (samples f n)) →
      (∀ n : ℕ, 0 < n → Integrable (fun X => treeLoss f (pick n X)) (samples f n) ∧
        (n:ℝ)^(2/3:ℝ) * ∫ X, treeLoss f (pick n X) ∂samples f n ≤ C₁) ∧
      ∀ a < C * J f, ∀ᶠ n : ℕ in atTop, a ≤ (n:ℝ)^(2/3:ℝ) * ∫ X, treeLoss f (pick n X) ∂samples f n := by
  obtain ⟨C₁, h1, h2⟩ := greedy_one_bin h
  refine ⟨C₁, h1, fun pick hp => ?_⟩
  simp only [samples_eq] at hp ⊢
  obtain ⟨h3, h4⟩ := h2 pick fun n => ⟨(hp n).1, (hp n).2⟩
  refine ⟨h3, fun a ha => ?_⟩
  have h5 := h4 (C * J f - a) (sub_pos.mpr ha)
  rwa [show OracleCount.SharpRisk.sharpC * (∫ x in (0:ℝ)..1, (f x * |deriv f x|)^(2/3:ℝ)) = C * J f from rfl, sub_sub_cancel] at h5

/-- **A safe start.** Start from k equal bins, and add cuts in any way that lowers the true loss each time.

1. On every sample the loss in the end is at most that of the k bins.
2. Let the density not be uniform, and let k have the least mean loss. The mean loss in the end lies between two
   positive multiples of n^(-2/3).

The integral ∫⁻ is the mean if the loss is measurable, and the bounds do not need that. -/
theorem safe_start (hf : Density f) :
    (∀ (n : ℕ) (X : Sample n) (k : ℕ), 0 < k → ∀ P, Splitting f (cutAt X 0) (cutAt X 1) (evenStart X k) P →
      finalLoss f (cutAt X 0) (cutAt X 1) P ≤ loss f (hist X (OracleCount.FrequencyRule.evenBins k))) ∧
    (NotUniform f → ∃ a A : ℝ, 0 < a ∧ 0 < A ∧ ∀ᶠ n : ℕ in atTop, ∀ k, BestEven f n k →
      ∀ P : ∀ X : Sample n, ℕ → List (Cut (List.ofFn X)),
        (∀ X, Splitting f (cutAt X 0) (cutAt X 1) (evenStart X k) (P X)) →
        let mean := ∫⁻ X, ENNReal.ofReal (finalLoss f (cutAt X 0) (cutAt X 1) (P X)) ∂samples f n
        ENNReal.ofReal (a * (n:ℝ)^(-(2/3):ℝ)) ≤ mean ∧ mean ≤ ENNReal.ofReal (A * (n:ℝ)^(-(2/3):ℝ))) := by
  refine ⟨fun n X k hk P hP => ?_, fun hu => ?_⟩
  · rw [loss_hist]; exact GreedySafe.safe_start hf.h1 X hk hP
  · simp only [samples_eq]; exact safe_rate hf.h1 hu

/-- How smooth the density is on [A,D], where g is its derivative there: g is Hölder continuous with exponent p, or
the density has four continuous derivatives and p = 3. -/
inductive SmoothOn (f g : ℝ → ℝ) (A D : ℝ) : ℝ → Prop
  | holder {K p : ℝ} (hp : 0 < p) (h : ∀ x ∈ Icc A D, ∀ y ∈ Icc A D, |g x - g y| ≤ K * |x-y|^p) :
      SmoothOn f g A D p
  | four (h : ContDiffOn ℝ 4 f (Icc A D)) : SmoothOn f g A D 3

/-- **The first cuts split ∫ |f'|^(2/3) into equal halves, nearly.** Let the derivative g of the density have no
zero on [A,D]. There is one constant for all bins inside [A,D]: the best cut without noise of a bin of width w leaves
the shares 1/2 ± K w^p on its two sides. -/
theorem equal_shares {g : ℝ → ℝ} {A D p : ℝ} (hd : ∀ x ∈ Icc A D, HasDerivWithinAt f (g x) (Icc A D) x)
    (h0 : ∀ x ∈ Icc A D, g x ≠ 0) (hs : SmoothOn f g A D p) :
    ∃ K : ℝ, ∀ a c u, A ≤ a → a < c → c ≤ D → BestCut f a c u → |share g a u c - 1/2| ≤ K * (c-a)^p := by
  cases hs with
  | holder hp h =>
    obtain ⟨K, hK⟩ := GreedyShares.equal_shares hp hd h h0
    exact ⟨K, fun a c u h1 h2 h3 h4 => (hK a c u h1 h2 h3 h4).2⟩
  | four h =>
    rcases le_or_gt D A with hDA | hAD
    · exact ⟨0, fun a c u h1 h2 h3 => absurd h2 (by linarith)⟩
    have hg x (hx : x ∈ Icc A D) : derivWithin f (Icc A D) x = g x :=
      (hd x hx).derivWithin (uniqueDiffOn_Icc hAD x hx)
    obtain ⟨K, hK⟩ := cubic_shares h fun x hx => by rw [hg x hx]; exact h0 x hx
    refine ⟨K, fun a c u h1 h2 h3 h4 => ?_⟩
    have h5 := hK a c u h1 h2 h3 h4
    have e {v : ℝ} (h6 : a ≤ v) (h7 : v ≤ c) : ∫ x in a..v, |derivWithin f (Icc A D) x|^(2/3:ℝ) =
        ∫ x in a..v, |g x|^(2/3:ℝ) := intervalIntegral.integral_congr fun x hx => by
      rw [uIcc_of_le h6] at hx
      simp only [hg x ⟨h1.trans hx.1, hx.2.trans (h7.trans h3)⟩]
    rw [share, e h4.1.1.le h4.1.2.le, e h2.le le_rfl] at h5
    rw [share]; exact_mod_cast h5

/-- **Stopped means stopped.** Take a bin from l to r of any histogram and any sample, and any finite set of cuts cs
inside it.

1. Let f be monotone on the bin. If no single cut lowers the loss, the cuts cs do not either.
2. Let f be linear on the bin. If the cuts cs lower the loss, one of them alone gains at least half as much. -/
theorem stuck {X : List ℝ} {l r : Cut X} {cs : List (Cut X)} (hcs : GreedyStuck.Cuts l cs r) :
    ((MonotoneOn f (Icc l.x r.x) ∨ AntitoneOn f (Icc l.x r.x)) →
      (∀ c : Cut X, l.x < c.x → c.x < r.x → GreedyStuck.loss f l [] r ≤ GreedyStuck.loss f l [c] r) →
      GreedyStuck.loss f l [] r ≤ GreedyStuck.loss f l cs r) ∧
    ((∃ a b : ℝ, ∀ x ∈ Icc l.x r.x, f x = a + b*x) → GreedyStuck.loss f l cs r < GreedyStuck.loss f l [] r →
      ∃ c ∈ cs, GreedyStuck.loss f l [] r - GreedyStuck.loss f l cs r ≤
        2 * (GreedyStuck.loss f l [] r - GreedyStuck.loss f l [c] r)) :=
  ⟨fun hf h => stuck_of_monotone hf h hcs, fun ⟨_, _, hf⟩ h => gain_le_two_mul hcs hf h⟩

end Survey
