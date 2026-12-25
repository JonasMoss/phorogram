module

public import TameBins.NormalInterface
public import TameBins.GapExist

/-!
# The parts of `RestSmall`

`RestSmall` follows from three statements, each on one piece of the line (`restSmall_of_parts` in
`RestMain`). Let `s` be the knots of a best histogram with the least, or the greatest, count.
`inside I s` is the number of its occupied bins that lie in the interval `I`.

* `ArmSmall`: a one-sided neighbourhood `I` of a special point, or of an end of the line. Then
  `inside I s` is close to a statistic `Y` of the data near `I` that has a small variance. The
  variance is taken in the Poisson model.
* `WindowClose`: a compact window `I`. Then `inside I s` is close to the count of the histogram
  problem on `I`. This is proved (`windowClose` in `RestWindow`).
* `FlatClose`: a flat interval. Then `inside I s` is close to the count of the histogram problem on
  this interval.

"Close" means up to a random variable with a second moment of at most `δ n`, for every `δ > 0` and
all large `n`. A best histogram is a core with the least loss, see `GapCore.lean`: its end bins may be
infinitely long, and they are not counted in `inside`.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
@[expose] public section
namespace TameBins.Rest
open OracleCount (Batch draw poissonSample)
open OracleCount.CLT (winLo winHi countField)
open FreeCuts (Knot)

/-- The number of occupied bins between neighbouring knots that lie in the interval `I`. -/
def inside (I : Set ℝ) : List Knot → ℕ
  | [] => 0
  | [_] => 0
  | p :: q :: s => (open Classical in if p.2 < q.2 ∧ p.1 ∈ I ∧ q.1 ∈ I then 1 else 0) +
      inside I (q :: s)

/-- For almost every sample, the number of bins that lie in `I` is within `E` of `T`, for all best
histograms with `count` bins. -/
def Within (f : ℝ → ℝ) (D : Set ℝ) (count : ∀ n : ℕ, (Fin n → ℝ) → ℕ) (I : Set ℝ) (n : ℕ)
    (T E : (Fin n → ℝ) → ℝ) : Prop :=
  ∀ᵐ X ∂samples f n, ∀ s, Gap.IsBest f D X s → (Gap.cells n s).length = count n X →
    |(inside I s : ℝ) - T X| ≤ E X

/-- The same with an error whose second moment is at most `δ n`. -/
def Close (f : ℝ → ℝ) (D : Set ℝ) (count : ∀ n : ℕ, (Fin n → ℝ) → ℕ) (I : Set ℝ) (δ : ℝ) (n : ℕ)
    (T : (Fin n → ℝ) → ℝ) : Prop :=
  ∃ E, MemLp E 2 (samples f n) ∧ ∫ X, E X ^ 2 ∂samples f n ≤ δ * n ∧ Within f D count I n T E

/-! ## Arms -/

/-- The two ends of the line, and the two sides of a point. -/
inductive End
  | top
  | bot
  | right (z : ℝ)
  | left (z : ℝ)

/-- The neighbourhoods of an end. -/
def End.filter : End → Filter ℝ
  | top => atTop
  | bot => atBot
  | right z => 𝓝[>] z
  | left z => 𝓝[<] z

/-- The arm between the end and the point `c`. -/
def End.arm (c : ℝ) : End → Set ℝ
  | top => Ici c
  | bot => Iic c
  | right z => Icc z c
  | left z => Icc c z

/-- Near the end `f` is positive and smooth, `f'` has no zero, and `f` is convex or concave. -/
def CurvedEnd (f : ℝ → ℝ) (e : End) : Prop :=
  ∃ U ∈ e.filter, U.OrdConnected ∧ ∀ a ∈ U, ∀ b ∈ U, a < b → Curved f a b

/-- **An arm with a small variance.** `Y` is a statistic of the data in a set `O` that has at most
half of the probability, and does not depend on `n`. Its variance is that in the Poisson model: the
number of observations is a Poisson variable with mean `n`. The comparison with best histograms is
for samples of size `n`, and the error may depend on the whole sample. (An error that is a function
of the data in `O` would be too much to ask: with positive probability all other observations are so
close together that one wide bin covers the arm.) -/
def SmallArm (f : ℝ → ℝ) (D : Set ℝ) (count : ∀ n : ℕ, (Fin n → ℝ) → ℕ) (I : Set ℝ) (δ : ℝ) : Prop :=
  ∃ O : Set ℝ, MeasurableSet O ∧ (law f).real O ≤ 1 / 2 ∧ ∀ᶠ n : ℕ in atTop, ∃ Y : Batch → ℝ,
    Measurable[countField O] Y ∧ MemLp Y 2 (poissonSample (law f) n) ∧
    Var[Y; poissonSample (law f) n] ≤ δ * n ∧ Close f D count I δ n (fun X => Y (draw n X))

/-- **The interface for the arms.** Each end at which `f` is curved has arms that are as short as we
like and have a variance as small as we like. The least and the greatest count are separate
statements, and may use different arms. -/
def ArmSmall : Prop := ∀ f D, Shape f → IsDomain f D → ∀ e : End, CurvedEnd f e →
  ∀ δ : ℝ, 0 < δ →
    (∃ᶠ c in e.filter, SmallArm f D (fun _ X => least f D X) (e.arm c) δ) ∧
    ∃ᶠ c in e.filter, SmallArm f D (fun _ X => greatest f D X) (e.arm c) δ

/-! ## Windows and flat intervals -/

/-- **The interface for windows**: for best histograms the bins in a compact window `[u,w]` inside of
a curved piece are as many as in the problem on the window, up to `o(√n)` in mean square. This is
proved in `RestWindow.lean`. -/
def WindowClose : Prop := ∀ f D, Density f → IsDomain f D → ∀ a b u w, Curved f a b → a < u → u < w →
  w < b → ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
    Close f D (fun _ X => least f D X) (Icc u w) δ n (fun X => winLo f n u w (draw n X)) ∧
    Close f D (fun _ X => greatest f D X) (Icc u w) δ n (fun X => winHi f n u w (draw n X))

/-- **The interface for flat intervals**, at fixed `n`. -/
def FlatClose : Prop := ∀ f D, Shape f → IsDomain f D → ∀ (K : ℕ) (J : Fin K → Set ℝ), Flats f J →
  ∀ k, ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
    Close f D (fun _ X => least f D X) (Icc (sInf (J k)) (sSup (J k))) δ n
      (fun X => onFlat winLo f (J k) n (draw n X)) ∧
    Close f D (fun _ X => greatest f D X) (Icc (sInf (J k)) (sSup (J k))) δ n
      (fun X => onFlat winHi f (J k) n (draw n X))

/-- **The comparison on flat intervals** for best histograms, Theorem B of
`oracle/notes/flat-rayleigh.md`. `Δ` is the error, `M` the greatest count of the problem on `J`.
Every best histogram has at most `M + Δ` bins in `J`. More knots in `J` give a best histogram with at
least `M - Δ` bins there. And the knots inside of `J` can be left out except for two. -/
def FlatCompare : Prop := ∀ f D, Shape f → IsDomain f D → ∀ (K : ℕ) (J : Fin K → Set ℝ), Flats f J →
  ∀ k, ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop, ∃ Δ : (Fin n → ℝ) → ℝ, MemLp Δ 2 (samples f n) ∧
    ∫ X, Δ X ^ 2 ∂samples f n ≤ δ * n ∧ ∀ᵐ X ∂samples f n, ∀ s, Gap.IsBest f D X s →
      (inside (Icc (sInf (J k)) (sSup (J k))) s : ℝ) ≤ onFlat winHi f (J k) n (draw n X) + Δ X ∧
      (∃ s', Gap.IsBest f D X s' ∧ (∀ z ∈ s, z ∈ s') ∧ (∀ z ∈ s', z ∉ s → z.1 ∈ J k) ∧
        onFlat winHi f (J k) n (draw n X) - Δ X ≤ inside (Icc (sInf (J k)) (sSup (J k))) s') ∧
      ∃ s', Gap.IsBest f D X s' ∧ (∀ z, z.1 ∉ Icc (sInf (J k)) (sSup (J k)) → (z ∈ s' ↔ z ∈ s)) ∧
        inside (Icc (sInf (J k)) (sSup (J k))) s' ≤ 1

end TameBins.Rest
