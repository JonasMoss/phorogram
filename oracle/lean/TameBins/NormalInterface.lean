module

public import TameBins.Goals
public import CountClt.Interval
public import CountClt.Field

/-!
# The parts of the normal limit

`NormalLimit` follows from three statements (`normalLimit_of_parts` in `NormalAssembly`).

* `WindowNormal`: the normal limit for the histogram problem on one compact window [u,w) inside an
  open piece where f is positive and has a continuous derivative f' ≠ 0. Both ends of the window are knots, and the
  count is a function of the data in the window. The limit is independent of the data elsewhere.
* `FlatLimit`: the Rayleigh limit for the histogram problem on the flat intervals. Again both ends
  are knots, so this is a statement on uniform samples.
* `RestSmall`: the number of bins differs from the sum of these counts by a random variable with a
  variance of at most ε n. This is the part that sees critical points, zeros, ends and poles.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
@[expose] public section
namespace TameBins
open OracleCount (Batch draw)
open OracleCount.CLT (winLo winHi IsWin countField)

/-- A compact window inside an open piece on which f is positive and has a continuous derivative
f' ≠ 0. -/
structure IsWindow (f : ℝ → ℝ) (u w : ℝ) : Prop where
  lt : u < w
  room : ∃ ρ : ℝ, 0 < ρ ∧ ContDiffOn ℝ 1 f (Ioo (u-ρ) (w+ρ)) ∧
    ∀ x ∈ Ioo (u-ρ) (w+ρ), 0 < f x ∧ deriv f x ≠ 0

/-- A statistic, centred at its mean and divided by `√n`. -/
def cen (f : ℝ → ℝ) (T : ℕ → Batch → ℝ) (n : ℕ) (X : Fin n → ℝ) : ℝ :=
  (T n (draw n X) - ∫ Y, T n (draw n Y) ∂samples f n) / √n

/-- **The normal limit in one window.** The first line is the convergence of the characteristic
function, also after multiplication with any bounded statistic `Φ` of the data outside of the
window. The second line is the convergence of the variance. -/
def WindowNormal (v : ℝ≥0) : Prop := ∀ f, Density f → ∀ u w, IsWindow f u w → ∀ win, IsWin win →
  (∀ (t : ℝ) (Φ : ℕ → Batch → ℂ), (∀ n, 0 < n → Measurable[countField (Ico u w)ᶜ] (Φ n)) →
    (∀ n b, ‖Φ n b‖ ≤ 1) → Tendsto (fun n : ℕ =>
      (∫ X, Complex.exp (Complex.I * (t * cen f (fun n => win f n u w) n X : ℝ)) *
          Φ n (draw n X) ∂samples f n) -
        Complex.exp (-(v * (law f).real (Ico u w) * t ^ 2 / 2) : ℝ) *
          ∫ X, Φ n (draw n X) ∂samples f n) atTop (𝓝 0)) ∧
  Tendsto (fun n : ℕ => Var[fun X => win f n u w (draw n X); samples f n] / n) atTop
    (𝓝 (v * (law f).real (Ico u w)))

/-- The count of the histogram problem on the interval `J`. -/
def onFlat (win : (ℝ → ℝ) → ℕ → ℝ → ℝ → Batch → ℝ) (f : ℝ → ℝ) (J : Set ℝ) (n : ℕ) : Batch → ℝ :=
  win f n (sInf J) (sSup J)

/-- **The Rayleigh limit on flat intervals**, for the greatest count of the problem on each of them.
The least count is 1 if the interval has an observation, so there is nothing to prove for it. -/
def FlatLimit : Prop := ∀ f, Density f → ∀ (K : ℕ) (J : Fin K → Set ℝ), (∀ k, IsFlat f (J k)) →
  Pairwise (fun i j => Disjoint (J i) (J j)) →
    ConvergesTo f (fun n X k => cen f (onFlat winHi f (J k)) n X)
      (Measure.pi fun k => rayleigh.map fun z => √((law f).real (J k)) * (z - √(Real.pi / 2)))

/-- **The rest is small.** For every ε there are finitely many disjoint windows that carry all but
ε of the probability of `f' ≠ 0`, such that for large n the number of bins minus the counts of the
windows and of the flat intervals has a variance of at most ε n. -/
def RestSmallFor (count : ∀ n : ℕ, (Fin n → ℝ) → ℕ) (win : (ℝ → ℝ) → ℕ → ℝ → ℝ → Batch → ℝ)
    (f : ℝ → ℝ) {K : ℕ} (J : Fin K → Set ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (M : ℕ) (u w : Fin M → ℝ), (∀ i, IsWindow f (u i) (w i)) ∧
    Pairwise (fun i j => Disjoint (Ico (u i) (w i)) (Ico (u j) (w j))) ∧
    slopeMass f - ε ≤ ∑ i, (law f).real (Ico (u i) (w i)) ∧
    ∀ᶠ n : ℕ in atTop, Var[fun X => (count n X : ℝ) - ∑ i, win f n (u i) (w i) (draw n X) -
      ∑ k, onFlat win f (J k) n (draw n X); samples f n] ≤ ε * n

/-- The rest is small for the least and for the greatest count. -/
def RestSmall : Prop := ∀ f D, Shape f → IsDomain f D → ∀ (K : ℕ) (J : Fin K → Set ℝ), Flats f J →
  RestSmallFor (fun _ X => least f D X) winLo f J ∧
  RestSmallFor (fun _ X => greatest f D X) winHi f J

end TameBins
