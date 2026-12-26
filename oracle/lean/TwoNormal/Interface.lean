module

public import CantorBins.StairMain
public import CantorBins.SmoothBump
public import TameBins.FlatMove
public import TameBins.FlatSplit
public import TwoNormal.PinCalculus

/-!
# One density, two normal limits with different variances: the statements

`TwoVariances` is the theorem of `oracle/notes/variance-constant.md`. The other statements are its
parts. They can be proved independently of each other, and `TwoNormal.Main` puts them together.

A density `h` has exact flat intervals. For the sample size `n` one bump goes into the middle of
each of them (`bumped`). Its width is of the order `θ = 1 / log n`, its height of the order `1 /
√(nθ)`, so it is just barely visible. A best histogram has a knot near the bump if and only if a
certain number that depends only on the data near the bump, `relief`, is larger than four times
the square of the deviation at the middle. This decides on which lines the knots in the two halves
of the flat interval lie, and so the number of bins there (`pinNo`).

| Statement | Content |
|---|---|
| `Bumped` | `h` with bumps is in the class, and the bumps are small with all derivatives |
| `NearLaw` | from best histograms of `g` to all densities close to `g` |
| `PlainCount` | no bumps: nearly full best histograms have the greatest number of bins |
| `OuterCount` | the bins outside of the flat intervals do not depend on what is in these |
| `FlatFew` | moment bounds for the number of bins in a flat interval, and near the bump |
| `FlatLines` | the knots in each half of a flat interval lie near one of two known lines |
| `Decision` | the comparison of the two costs |
| `LineCount` | knots near a line: the number of bins is the number of crossings of this line |
| `HalfMoments` | the crossings of a line by a uniform sample, two moments |
| `PinMoments` | the moments of `pinNo` for one flat interval |
| `NoTie` | the two costs are rarely equal |
| `LawLimit` | independence and the central limit theorem for many small flat intervals |
| `Tower` | the density |
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal ContDiff
noncomputable section
@[expose] public section
namespace TwoNormal
open TameBins CantorBins
open TameBins.FlatPiece (ups line lam smp counts On sl uniformLaw Restricts)
open FreeCuts (Knot below)
open OracleCount (Batch draw iidLaw)
open OracleCount.CLT (countField)

/-! ## The theorem -/

/-- The variance of a slope of probability `q` and many small flat intervals with variance `s`.
For `s = 2 - π/2` this is `mixedVar q`. -/
def mixedWith (s q : ℝ) : ℝ≥0 := limitVar * q.toNNReal + ((1 - q) * s).toNNReal

/-- The mean square of the gap between the greatest and the least count on [0,1]. -/
def gapSq (f : ℝ → ℝ) (n : ℕ) : ℝ :=
  ∫ X, ((greatest f (Icc 0 1) X : ℝ) - least f (Icc 0 1) X) ^ 2 ∂samples f n

/-- The theorem for a given variance `s` of the flat intervals. -/
def TwoWith (s : ℝ) : Prop := ∀ η : ℝ, 0 < η → η < 1 / 2 →
  ∃ f, NearOne η f ∧ ContDiffOn ℝ ∞ f (Icc 0 1) ∧ slopeMass f ≤ η ∧
    (∀ a b c : ℝ, 0 ≤ a → a < b → b ≤ 1 → ¬ ∀ x ∈ Ioo a b, f x = c) ∧
    ∃ N N' : ℕ → ℕ, StrictMono N ∧ StrictMono N' ∧
      NormalAlong N (mixedVar (slopeMass f)) f ∧ NormalAlong N' (mixedWith s (slopeMass f)) f ∧
      ∀ M ∈ ({N, N'} : Set (ℕ → ℕ)), Tendsto (fun j => gapSq f (M j) / M j) atTop (𝓝 0)

/-- **One smooth density, two normal limits with different variances.** The gap between the
greatest and the least count is small along both sequences. -/
def TwoVariances : Prop := ∃ s : ℝ, 2 - Real.pi / 2 < s ∧ TwoWith s

/-! ## Densities -/

/-- The densities with exact flat intervals. -/
structure Level (h : ℝ → ℝ) : Prop where
  shape : Shape h
  domain : IsDomain h (Icc 0 1)
  cont : ContinuousOn h (Icc 0 1)
  low : ∀ x ∈ Icc (0 : ℝ) 1, 1 / 2 ≤ h x
  high : ∀ x ∈ Icc (0 : ℝ) 1, h x ≤ 3 / 2

/-- [0,1] has at most `C` cuts such that `g` is constant or curved between two of them. -/
def Pieces (g : ℝ → ℝ) (C : ℕ) : Prop := ∃ Z : Finset ℝ, Z.card ≤ C ∧ ∀ a b, 0 ≤ a → a < b → b ≤ 1 →
  (∀ z ∈ Z, z ∉ Ioo a b) → (∃ c, 0 < c ∧ ∀ x ∈ Ioo a b, g x = c) ∨ Curved g a b

/-- `f` is close to `g`. It is `g` plus a constant where `g` has no flat interval, and it has a
small tilt on each flat interval, up to errors that are small against the tilt. -/
structure Tilted (g : ℝ → ℝ) (ρ : ℝ) (f : ℝ → ℝ) : Prop where
  density : Density f
  domain : IsDomain f (Icc 0 1)
  close : ∀ x ∈ Icc (0 : ℝ) 1, |f x - g x| ≤ ρ
  slope : ∀ a b, 0 ≤ a → a < b → b ≤ 1 → (∀ S, IsFlat g S → Disjoint S (Ioo a b)) →
    ∃ c, ∀ x ∈ Ioo a b, f x = g x + c
  flat : ∀ S, IsFlat g S → ∃ κ δ : ℝ, 0 < δ ∧ ∀ x ∈ S, |f x - (κ + δ * x)| ≤ ρ * δ

/-- `g` is `h` outside of the intervals `J k`, and gives each of them the same probability. -/
structure Twin (h : ℝ → ℝ) {K : ℕ} (J : Fin K → Set ℝ) (g : ℝ → ℝ) : Prop where
  density : Density g
  domain : IsDomain g (Icc 0 1)
  off : ∀ x, (∀ k, x ∉ J k) → g x = h x
  mass : ∀ k, (law g).real (J k) = (law h).real (J k)

/-! ## The bumps -/

/-- The scale of the bumps. -/
def θ (n : ℕ) : ℝ := 1 / Real.log n

/-- The middle of an interval. -/
def mid (J : Set ℝ) : ℝ := (sInf J + sSup J) / 2

/-- One bump to the right of the middle of each interval `J k`. -/
def bumpSum (h : ℝ → ℝ) {K : ℕ} (J : Fin K → Set ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k, h (mid (J k)) / √(n * θ n) * Bumps.bump ((x - mid (J k)) * h (mid (J k)) / θ n)

/-- The density for the sample size `n`. -/
def bumped (h : ℝ → ℝ) {K : ℕ} (J : Fin K → Set ℝ) (n : ℕ) (x : ℝ) : ℝ := h x + bumpSum h J n x

/-- The law of one observation in a flat interval of probability `p` with a bump, scaled to
`[0,1)`. The bump lies in `[1/2, 1/2 + θ/p]`. -/
def flatLaw (n : ℕ) (p : ℝ) : Measure ℝ := uniformLaw.withDensity fun t =>
  ENNReal.ofReal (1 + Bumps.bump ((t - 1 / 2) * p / θ n) / √(n * θ n))

/-- **The bumps are harmless.** The density with bumps is in the class, with a bounded number of
pieces. In each flat interval the sample is an iid sample from `flatLaw`. -/
def Bumped : Prop := ∀ (h : ℝ → ℝ) (K : ℕ) (J : Fin K → Set ℝ), Level h → Flats h J →
  (∀ n, ContDiff ℝ ∞ (bumpSum h J n)) ∧
  (∀ (i : ℕ) (ε : ℝ), 0 < ε → ∀ᶠ n in atTop, ∀ x, ‖iteratedFDeriv ℝ i (bumpSum h J n) x‖ ≤ ε) ∧
  ∃ C, ∀ᶠ n : ℕ in atTop, Shape (bumped h J n) ∧ Twin h J (bumped h J n) ∧
    Pieces (bumped h J n) C ∧ ∀ k, IsProbabilityMeasure (flatLaw n ((law h).real (J k))) ∧
      Restricts n (law (bumped h J n)) (flatLaw n ((law h).real (J k)))
        (Ico (sInf (J k)) (sSup (J k))) (sInf (J k)) (sSup (J k) - sInf (J k))

/-! ## From one density to its neighbours -/

/-- The places inside of an occupied bin, but not at an observation, where the integral of the
histogram meets the data. -/
def contacts {n : ℕ} (X : Fin n → ℝ) (s : List Knot) : Set ℝ := {x | (∀ i, X i ≠ x) ∧
  ∃ u p q v, s = u ++ p :: q :: v ∧ p.2 < q.2 ∧ p.1 < x ∧ x < q.1 ∧
    (below X x : ℝ) = p.2 + sl p q * (x - p.1)}

/-- A core with at most `C` contacts. For `C = 0` this is `Stair.Full`. -/
def NearFull {n : ℕ} (C : ℕ) (X : Fin n → ℝ) (s : List Knot) : Prop := (contacts X s).encard ≤ C

/-- For samples of size `n` from `g` the nearly full best cores have about `V` bins. -/
def Fits (g : ℝ → ℝ) (n C : ℕ) (V : (Fin n → ℝ) → ℝ) (e : ℝ) : Prop :=
  ∃ E : (Fin n → ℝ) → ℝ, MemLp E 2 (samples g n) ∧ ∫ X, E X ^ 2 ∂samples g n ≤ e * n ∧
    ∀ᵐ X ∂samples g n, ∀ s, Gap.IsBest g (Icc 0 1) X s → NearFull C X s →
      |((Gap.cells n s).length : ℝ) - V X| ≤ E X

/-- The law of `V`, centred and divided by `√n`. -/
def spread (g : ℝ → ℝ) (n : ℕ) (V : (Fin n → ℝ) → ℝ) : Measure ℝ :=
  (samples g n).map fun X => (V X - ∫ Y, V Y ∂samples g n) / √n

/-- **All densities close to `g`.** A best histogram of a tilted density has few contacts, since
nothing is flat. So for a sample from `g` its bins are those of a nearly full best core of `g`. If
all these have about `V` bins, both counts of the tilted density have nearly the law of `V`. The
distance `ρ` may depend on everything, but `e` only on `ε` and the bound `B` for the variance. -/
def NearLaw : Prop := ∀ ε B : ℝ, 0 < ε → 0 ≤ B → ∃ e : ℝ, 0 < e ∧
  ∀ (g : ℝ → ℝ) (C n : ℕ) (V : (Fin n → ℝ) → ℝ), Shape g → IsDomain g (Icc 0 1) →
    (∀ x ∈ Icc (0 : ℝ) 1, 1 / 4 ≤ g x ∧ g x ≤ 2) → Pieces g C → 1 / e ≤ n →
    MemLp V 2 (samples g n) → ∫ X, (V X - ∫ Y, V Y ∂samples g n) ^ 2 ∂samples g n ≤ B * n →
    Fits g n (10 * (C + 1)) V e → ∃ ρ : ℝ, 0 < ρ ∧ ∀ f, Tilted g ρ f →
      Stair.Stage ε ((samples f n).map (centred (least f (Icc 0 1)) f n)) (spread g n V) ∧
      Stair.Stage ε ((samples f n).map (centred (greatest f (Icc 0 1)) f n)) (spread g n V) ∧
      gapSq f n ≤ ε * n

/-- **Without bumps** the nearly full best cores have about `greatest h` bins. -/
def PlainCount : Prop := ∀ (h : ℝ → ℝ) (K : ℕ) (J : Fin K → Set ℝ), Level h → Flats h J →
  ∀ (C : ℕ) (e : ℝ), 0 < e → ∀ᶠ n : ℕ in atTop,
    Fits h n C (fun X => (greatest h (Icc 0 1) X : ℝ)) e

/-! ## Outside of the flat intervals -/

/-- The closed interval with the same ends as `J`. -/
def shut (J : Set ℝ) : Set ℝ := Icc (sInf J) (sSup J)

/-- `R` depends only on the data outside of the intervals `J k`. Up to a small error, all best cores
of all twins of `h` have `R` bins outside of these intervals. -/
def Outer (h : ℝ → ℝ) {K : ℕ} (J : Fin K → Set ℝ) (n : ℕ) (δ : ℝ) (R : Batch → ℝ) : Prop :=
  Measurable[countField (⋃ k, J k)ᶜ] R ∧ MemLp (fun X => R (draw n X)) 2 (samples h n) ∧
  ∀ g, Twin h J g → ∃ E : (Fin n → ℝ) → ℝ, MemLp E 2 (samples g n) ∧
    ∫ X, E X ^ 2 ∂samples g n ≤ δ * n ∧
    ∀ᵐ X ∂samples g n, ∀ s, Gap.IsBest g (Icc 0 1) X s →
      |((Gap.cells n s).length : ℝ) - ∑ k, (Rest.inside (shut (J k)) s : ℝ) - R (draw n X)| ≤ E X

/-- **The bins outside of the flat intervals.** `n` is large for all twins at once. -/
def OuterCount : Prop := ∀ (h : ℝ → ℝ) (K : ℕ) (J : Fin K → Set ℝ), Level h → Flats h J →
  ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop, ∃ R, Outer h J n δ R

/-! ## The number of bins in a flat interval, as a function of the data -/

/-- Half the width of the zone around the bump, in a flat interval of probability `p` scaled to
[0,1]. It tends to 0, but it is many times the width `θ/p` of the bump. -/
def reach (n : ℕ) (p : ℝ) : ℝ := θ n ^ (1 / 4 : ℝ) / p

/-- The gain in one bin between the places `1/2 + u θ/p` and `1/2 + v θ/p` near the bump: what a
constant height would cost there because of the bump, minus the cost of the noise. -/
def step (n : ℕ) (p : ℝ) {m : ℕ} (Y : Fin m → ℝ) (u v : ℚ) : ℝ :=
  let M := n * θ n
  let y := (below Y (1 / 2 + v * θ n / p) : ℝ) - below Y (1 / 2 + u * θ n / p) - M * (v - u)
  let x := √M * ∫ t in (u : ℝ)..v, Bumps.bump t
  y * (2 * x - y) / (M * (v - u))

/-- The gain of a row of knots. -/
def gain (n : ℕ) (p : ℝ) {m : ℕ} (Y : Fin m → ℝ) : List ℚ → ℝ
  | u :: v :: l => step n p Y u v + gain n p Y (v :: l)
  | _ => 0

/-- The rows of knots near the bump. The unit is the width of the bump. -/
def Rows (n : ℕ) : Set (List ℚ) :=
  {l | l.Pairwise (· < ·) ∧ ∀ u ∈ l, |(u : ℝ)| ≤ θ n ^ (-(3 / 4) : ℝ)}

/-- **The greatest gain near the bump.** It lies between 0 and `∫ bump²`. Only the data in the zone
matter, and `p` only scales the places. -/
def relief (n : ℕ) (p : ℝ) {m : ℕ} (Y : Fin m → ℝ) : ℝ := ⨆ l : Rows n, gain n p Y l

/-- The deviation of the data at the left end of the zone. -/
def tilt (n : ℕ) (p : ℝ) {m : ℕ} (Y : Fin m → ℝ) : ℝ :=
  ((below Y (1 / 2 - reach n p) : ℝ) - m * (1 / 2 - reach n p)) / √m

/-- The number of crossings to the left and to the right of the zone, for the curves `v` and `w`. -/
def sides (n : ℕ) (p : ℝ) {m : ℕ} (Y : Fin m → ℝ) (v w : ℝ → ℝ) : ℕ :=
  ups v Y (Ioc 0 (1 / 2 - reach n p)) + ups w Y (Ioc (1 / 2 + reach n p) 1)

open Classical in
/-- **The number of bins in a flat interval.** If the deviation at the middle is small, the lines go
through the data at the ends of the zone. Otherwise there is one line. -/
def pinNo (n : ℕ) (p : ℝ) {m : ℕ} (Y : Fin m → ℝ) : ℕ :=
  if 4 * tilt n p Y ^ 2 < relief n p Y then
    sides n p Y (lam Y 0 (1 / 2 - reach n p)) (lam Y (1 / 2 + reach n p) 1)
  else sides n p Y (lam Y 0 1) (lam Y 0 1)

/-! ## The best histograms in a flat interval -/

/-- The data in the interval `J`, scaled to [0,1]. -/
def part (J : Set ℝ) {n : ℕ} (X : Fin n → ℝ) := smp (sInf J) (sSup J) X

/-- The left end of the zone around the bump. -/
def zoneL (J : Set ℝ) (n : ℕ) (p : ℝ) : ℝ := sInf J + (sSup J - sInf J) * (1 / 2 - reach n p)

/-- The right end of the zone around the bump. -/
def zoneR (J : Set ℝ) (n : ℕ) (p : ℝ) : ℝ := sInf J + (sSup J - sInf J) * (1 / 2 + reach n p)

/-- One of the knots lies near the bump. -/
def Touches (J : Set ℝ) (n : ℕ) (p : ℝ) (s : List Knot) : Prop :=
  ∃ z ∈ s, z.1 ∈ Icc (zoneL J n p) (zoneR J n p)

/-- In `[α,β]` the knots follow the curve `v` up to `e`: the counts at the knots are on one line
near `v`. Off two places `t₁`, `t₂` the histogram is a line near `v` in each interval, and each
meeting of this line with the data is a knot or a contact. This is what `FlatPiece.structure_flat`
gives. -/
def Follows (n : ℕ) (α β e : ℝ) (v : ℝ → ℝ) (s : List Knot) : Prop :=
  ((counts (Icc α β) s).card ≤ 1 ∨ ∃ r d : ℝ, |r + d * α - v α| ≤ e ∧ |r + d * β - v β| ≤ e ∧
    ∀ w ∈ s, w.1 ∈ Icc α β → (w.2 : ℝ) = r + d * w.1) ∧
  ∃ t₁ t₂ : ℝ, ∀ a b, α ≤ a → a < b → b ≤ β → t₁ ∉ Ioo a b → t₂ ∉ Ioo a b →
    ∃ r d : ℝ, |r + d * a - v a| ≤ e ∧ |r + d * b - v b| ≤ e ∧
      (0 < d → ∀ z : Knot, a < z.1 → z.1 ≤ b → (z.2 : ℝ) = r + d * z.1 → 0 < z.2 → z.2 < n → On s z)

/-- A statement about all best cores of `h` with bumps and each flat interval, with its probability.
It holds for large `n`, up to an event of probability `η`. -/
def Usually (h : ℝ → ℝ) {K : ℕ} (J : Fin K → Set ℝ) (η : ℝ)
    (P : ∀ n : ℕ, (Fin n → ℝ) → List Knot → Set ℝ → ℝ → Prop) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∃ S : Set (Fin n → ℝ), MeasurableSet S ∧
    (samples (bumped h J n) n).real S ≤ η ∧ ∀ X ∉ S, ∀ s, Gap.IsBest (bumped h J n) (Icc 0 1) X s →
      ∀ k, P n X s (J k) ((law h).real (J k))

/-- **Bounds for the number of bins** in the flat intervals and near the bumps. -/
def FlatFew : Prop := ∀ (h : ℝ → ℝ) (K : ℕ) (J : Fin K → Set ℝ), Level h → Flats h J →
  (∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ∃ Y : (Fin n → ℝ) → ℝ, (∀ X, 0 ≤ Y X) ∧
    MemLp Y 3 (samples (bumped h J n) n) ∧
    ∫ X, Y X ^ 3 ∂samples (bumped h J n) n ≤ C * (n : ℝ) ^ (3 / 2 : ℝ) ∧
    ∀ᵐ X ∂samples (bumped h J n) n, ∀ s, Gap.IsBest (bumped h J n) (Icc 0 1) X s →
      ∀ k, (Rest.inside (shut (J k)) s : ℝ) ≤ Y X) ∧
  ∀ η : ℝ, 0 < η → Usually h J η fun n _ s S p =>
    (Rest.inside (Icc (zoneL S n p) (zoneR S n p)) s : ℝ) ≤ η * √n

/-- **The lines.** With a knot near the bump, the knots on both sides lie near the chords of the
data between the zone and the ends of the flat interval. With no knot there, all lie near one
chord. -/
def FlatLines : Prop := ∀ (h : ℝ → ℝ) (K : ℕ) (J : Fin K → Set ℝ), Level h → Flats h J →
  ∀ η : ℝ, 0 < η → Usually h J η fun n X s S p =>
    (Touches S n p s →
      Follows n (sInf S) (zoneL S n p) (η * √n) (lam X (sInf S) (zoneL S n p)) s ∧
      Follows n (zoneR S n p) (sSup S) (η * √n) (lam X (zoneR S n p) (sSup S)) s) ∧
    (¬ Touches S n p s →
      Follows n (sInf S) (zoneL S n p) (η * √n) (lam X (sInf S) (sSup S)) s ∧
      Follows n (zoneR S n p) (sSup S) (η * √n) (lam X (sInf S) (sSup S)) s)

/-- **The decision.** A best histogram has a knot near the bump only if this pays, and it has none
only if this does not pay, up to `η`. -/
def Decision : Prop := ∀ (h : ℝ → ℝ) (K : ℕ) (J : Fin K → Set ℝ), Level h → Flats h J →
  ∀ η : ℝ, 0 < η → Usually h J η fun n X s S p =>
    (Touches S n p s → 4 * tilt n p (part S X) ^ 2 ≤ relief n p (part S X) + η) ∧
    (¬ Touches S n p s → relief n p (part S X) ≤ 4 * tilt n p (part S X) ^ 2 + η)

/-- **The bins along a line.** If the knots in one half follow one of the two lines, the number of
bins there is the number of crossings of this line. -/
def LineCount : Prop := ∀ (h : ℝ → ℝ) (K : ℕ) (J : Fin K → Set ℝ), Level h → Flats h J →
  ∀ η : ℝ, 0 < η → ∃ γ : ℝ, 0 < γ ∧ Usually h J η fun n X s S p => ∀ C : ℕ, NearFull C X s →
    let Y := part S X
    let w := reach n p
    (Follows n (sInf S) (zoneL S n p) (γ * √n) (lam X (sInf S) (zoneL S n p)) s →
      |(Rest.inside (Icc (sInf S) (zoneL S n p)) s : ℝ) - ups (lam Y 0 (1 / 2 - w)) Y
        (Ioc 0 (1 / 2 - w))| ≤ η * √n + C) ∧
    (Follows n (sInf S) (zoneL S n p) (γ * √n) (lam X (sInf S) (sSup S)) s →
      |(Rest.inside (Icc (sInf S) (zoneL S n p)) s : ℝ) - ups (lam Y 0 1) Y
        (Ioc 0 (1 / 2 - w))| ≤ η * √n + C) ∧
    (Follows n (zoneR S n p) (sSup S) (γ * √n) (lam X (zoneR S n p) (sSup S)) s →
      |(Rest.inside (Icc (zoneR S n p) (sSup S)) s : ℝ) - ups (lam Y (1 / 2 + w) 1) Y
        (Ioc (1 / 2 + w) 1)| ≤ η * √n + C) ∧
    (Follows n (zoneR S n p) (sSup S) (γ * √n) (lam X (sInf S) (sSup S)) s →
      |(Rest.inside (Icc (zoneR S n p) (sSup S)) s : ℝ) - ups (lam Y 0 1) Y
        (Ioc (1 / 2 + w) 1)| ≤ η * √n + C)

/-! ## The moments for one flat interval -/

/-- **The crossings of a line by a uniform sample.** `k` observations on [0,1] and a line from 0 to
`d`, with `d - k` of the order `√k`. -/
def HalfMoments : Prop := ∀ A η : ℝ, 0 < η → ∀ᶠ k : ℕ in atTop, ∀ d : ℝ, |d - k| ≤ A * √k →
  |(∫ Y, (ups (line 0 d) Y (Ioc 0 1) : ℝ) ∂iidLaw uniformLaw k) / √k -
    √2 * halfMean (|d - k| / √(2 * k))| ≤ η ∧
  |(∫ Y, (ups (line 0 d) Y (Ioc 0 1) : ℝ) ^ 2 ∂iidLaw uniformLaw k) / k -
    2 * halfSecond (|d - k| / √(2 * k))| ≤ η

/-- Along the sample sizes `N j` the number `pinNo` for `m` observations in a flat interval has the
mean `e₁ √m` and the variance `s m`. The numbers do not depend on the probability `p` of the
interval. `C` bounds the fourth moment. -/
structure PinLaw (N : ℕ → ℕ) (s e₁ C : ℝ) : Prop where
  meas : ∀ (n m : ℕ) (p : ℝ), 0 < p → Measurable (pinNo n p : (Fin m → ℝ) → ℕ)
  moments : ∀ p A η : ℝ, 0 < p → p ≤ 1 → 0 < η → ∀ᶠ j in atTop, ∀ m : ℕ,
    |(m : ℝ) - N j * p| ≤ A * √(N j) →
      |∫ Y, (pinNo (N j) p Y : ℝ) ∂iidLaw (flatLaw (N j) p) m - e₁ * √m| ≤ η * √m ∧
      |∫ Y, (pinNo (N j) p Y : ℝ) ^ 2 ∂iidLaw (flatLaw (N j) p) m - (s + e₁ ^ 2) * m| ≤ η * m
  fourth : ∀ p : ℝ, 0 < p → p ≤ 1 → ∀ᶠ j in atTop, ∀ m : ℕ,
    ∫ Y, (pinNo (N j) p Y : ℝ) ^ 4 ∂iidLaw (flatLaw (N j) p) m ≤ C * m ^ 2

/-- **The variance on a flat interval with a bump is larger than on one without.** -/
def PinMoments : Prop := ∃ (N : ℕ → ℕ) (s e₁ C : ℝ), StrictMono N ∧ 2 - Real.pi / 2 < s ∧
  PinLaw N s e₁ C

/-- **The two costs are rarely equal.** -/
def NoTie : Prop := ∀ p A η : ℝ, 0 < p → p ≤ 1 → 0 < η → ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ n : ℕ in atTop,
  ∀ m : ℕ, |(m : ℝ) - n * p| ≤ A * √n → (iidLaw (flatLaw n p) m).real
    {Y | |4 * tilt n p Y ^ 2 - relief n p Y| ≤ γ} ≤ η

/-! ## The law of the count, and the density -/

/-- The bins outside of the flat intervals and `pinNo` for each of these. -/
def guess (h : ℝ → ℝ) {K : ℕ} (J : Fin K → Set ℝ) (n : ℕ) (R : Batch → ℝ) (X : Fin n → ℝ) : ℝ :=
  R (draw n X) + ∑ k, (pinNo n ((law h).real (J k)) (part (J k) X) : ℝ)

/-- **Independence and the central limit theorem.** Given the data outside and the numbers of
observations in the flat intervals, the samples in these are independent. If all of them have small
probability, the sum is nearly normal. -/
def LawLimit : Prop := ∀ (N : ℕ → ℕ) (s e₁ C : ℝ), StrictMono N → 0 < s → PinLaw N s e₁ C →
  ∀ ε : ℝ, 0 < ε → ∃ ϖ : ℝ, 0 < ϖ ∧ ∀ (h : ℝ → ℝ) (K : ℕ) (J : Fin K → Set ℝ), Level h →
    Flats h J → (∀ k, (law h).real (J k) ≤ ϖ) → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ j in atTop, ∀ R,
      Outer h J (N j) δ R →
        MemLp (guess h J (N j) R) 2 (samples (bumped h J (N j)) (N j)) ∧
        Stair.Stage ε (spread (bumped h J (N j)) (N j) (guess h J (N j) R))
          (gaussianReal 0 (mixedWith s (slopeMass h)))

/-- For samples of size `n` from `f` both counts are nearly normal with variance `w`, and their gap
is small. -/
def Good (ε : ℝ) (w : ℝ≥0) (f : ℝ → ℝ) (n : ℕ) : Prop := Stair.Close ε w f n ∧ gapSq f n ≤ ε * n

/-- **The first kind of stage**: densities close to one with many small flat intervals. -/
def FirstStage : Prop := ∀ ε : ℝ, 0 < ε → ∃ ϖ : ℝ, 0 < ϖ ∧
  ∀ (h : ℝ → ℝ) (K : ℕ) (J : Fin K → Set ℝ), Level h → Flats h J →
    (∀ k, (law h).real (J k) ≤ ϖ) → ∀ᶠ n : ℕ in atTop, ∃ ρ : ℝ, 0 < ρ ∧
      ∀ f, Tilted h ρ f → Good ε (mixedVar (slopeMass h)) f n

/-- **The second kind of stage**: densities close to one with bumps. -/
def SecondStage (N : ℕ → ℕ) (s : ℝ) : Prop := ∀ ε : ℝ, 0 < ε → ∃ ϖ : ℝ, 0 < ϖ ∧
  ∀ (h : ℝ → ℝ) (K : ℕ) (J : Fin K → Set ℝ), Level h → Flats h J →
    (∀ k, (law h).real (J k) ≤ ϖ) → ∀ᶠ j in atTop, ∃ ρ : ℝ, 0 < ρ ∧
      ∀ f, Tilted (bumped h J (N j)) ρ f → Good ε (mixedWith s (slopeMass h)) f (N j)

/-- **The tower.** One density is close to a stage of each kind infinitely often. -/
def Tower : Prop := ∀ (N : ℕ → ℕ) (s : ℝ), StrictMono N → 0 < s → Bumped → FirstStage →
  SecondStage N s → TwoWith s

/-! ## A step between the parts -/

/-- **The number of bins in the flat intervals**, for nearly full best cores. It follows from
`FlatFew`, `FlatLines`, `Decision`, `LineCount`, `NoTie` and `Bumped`. -/
def FlatCount : Prop := ∀ (h : ℝ → ℝ) (K : ℕ) (J : Fin K → Set ℝ), Level h → Flats h J →
  ∀ (C : ℕ) (η : ℝ), 0 < η → Usually h J η fun n X s S p => NearFull C X s →
    |(Rest.inside (shut S) s : ℝ) - pinNo n p (part S X)| ≤ η * √n

end TwoNormal
