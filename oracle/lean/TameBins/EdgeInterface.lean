module

public import TameBins.ZoneInterface
public import Rigid.HardMin
import Mathlib.Tactic

/-!
# Critical ends: the statements

The parts of the proof that short arms at a critical end have a small variance. Critical ends are
the poles and tails of order exactly 1. See sections 6 and 7 of
`oracle/notes/tame-variance-soft.md` and sections 2 and 3 of
`oracle/reviews/tame-variance-soft-referee-b.md`. `t > 0` is the distance to the pole, or to 0 for
a tail, and `f` falls in `t`. The arm is cut off at a power of 2 (`Tip`), and `Y` is the count of
the problem on the compact interval that is left.

**One language.** All statements on best histograms are for lists of knots, for a sample
`X : Fin m → ℝ` of any size `m` and for the mass `V x = n ∫_0^x f`, where `n` is not tied to `m`
(`Opt`). So they serve the Poisson model and exactly `n` observations.

| Statement | Content | Uses |
|---|---|---|
| `ArmMove`, `SlowEnd` | reflection and translation; the order is in `[7/8, 9/8]`, as `Slow` | |
| `PartsWin`, `OptExists`, `CutInsert` | the counts of a window, existence, a cut made to a knot | |
| `LineBound`, `PoissonEnvelope` | noise; an envelope of local data | `envelopeNear` |
| `SparseKnot` | one observation in a sparse block is a knot | |
| `SmallCell`, `DenseCell`, `SparseCell` | the cells and their events | all above, `Long.Tame` |
| `Division`, `RunBound` | the arm as a row of cells; runs of bad cells | |
| `RowGoal` | the row, `rowGoal_of_parts` | the five above |
| `RowCut`, `EfronCuts` | the change of the count by a cut; Efron and Stein with cuts | |
| `RowVar` | the variance of `Y` | `RowCut`, `EfronCuts`, `PartsWin` |
| `TipExists`, `PoleKnot`, `OuterEnd` | the ends of the arm, exactly `n` data | `NoLongBin` |
| `EdgeError` | best histograms and `Y`, exactly `n` observations | `RowCut`, the three above |

`armCritical_of_parts` puts them together and gives `Zone.ArmCritical`.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
@[expose] public section
namespace TameBins.Edge
open OracleCount (Batch draw poissonSample countIn)
open OracleCount.CLT (winCounts winLo winHi IsWin countField)
open FreeCuts (Knot below upto)
open Rest (End Close SmallArm CurvedEnd inside)
open Zone (Both)

variable {f : ℝ → ℝ} {V : ℝ → ℝ} {I D : Set ℝ} {m n N : ℕ} {X : Fin m → ℝ} {C c κ p₀ : ℝ}

/-! ## Best parts of histograms -/

/-- The expected number of observations between 0 and `x` (negative for `x < 0`). -/
def mass (f : ℝ → ℝ) (n : ℕ) (x : ℝ) : ℝ := n * ∫ t in (0 : ℝ)..x, f t

/-- `n²` times the part of the loss of the bin between two knots. -/
def price (V : ℝ → ℝ) (p q : Knot) : ℝ :=
  ((q.2 : ℝ) - p.2) * ((q.2 : ℝ) - p.2 - 2 * (V q.1 - V p.1)) / (q.1 - p.1)

/-- The sum over the bins. -/
def total (V : ℝ → ℝ) : List Knot → ℝ
  | p :: q :: s => price V p q + total V (q :: s)
  | _ => 0

/-- Knots in `I` from `p` to the knot `e`. For `e = none` the last bin is infinitely long, it costs
nothing, and any knot may be the last one. -/
structure IsPart (I : Set ℝ) (X : Fin m → ℝ) (p : Knot) (e : Option Knot) (s : List Knot) :
    Prop where
  chain : Steps s
  first : s.head? = some p
  last : ∀ q ∈ e, s.getLast? = some q
  mem : ∀ z ∈ s, z ∈ Gap.knots I X

/-- The best lists. -/
def Opt (V : ℝ → ℝ) (I : Set ℝ) (X : Fin m → ℝ) (p : Knot) (e : Option Knot) (s : List Knot) :
    Prop := IsPart I X p e s ∧ ∀ s', IsPart I X p e s' → total V s ≤ total V s'

/-- The numbers of occupied bins of the best lists. An infinitely long bin is not counted. -/
def counts (V : ℝ → ℝ) (I : Set ℝ) (X : Fin m → ℝ) (p : Knot) (e : Option Knot) : Set ℕ :=
  {k | ∃ s, Opt V I X p e s ∧ (contents s).length = k}

/-- **The counts of a window** for a sample of any size, compare `Zone.WinParts`. -/
def PartsWin : Prop := ∀ (f : ℝ → ℝ) (I : Set ℝ) (n m : ℕ) (X : Fin m → ℝ) (a b : ℝ), Density f →
  0 < n → Function.Injective X → a < b → Icc a b ⊆ I → ContinuousOn f (Icc a b) →
    winCounts f n a b (draw m X) = counts (mass f n) I X (a, below X a) (some (b, below X b))

/-- **Best parts exist**, between two knots, and from a knot to infinity. -/
def OptExists : Prop := ∀ (f : ℝ → ℝ) (I : Set ℝ) (n m : ℕ) (X : Fin m → ℝ) (p : Knot)
  (e : Option Knot), Density f → 0 < n → Function.Injective X → IsClosed I →
    (∃ s, IsPart I X p e s) → (counts (mass f n) I X p e).Nonempty

/-- **A cut can be made to a knot** (`Gap.best_with_cut` for a sample of any size). A best list has
knots `x`, `y` on both sides of a cut `τ`. Then it can be changed between `x` and `y` so that it
has the knot `τ`, and it is still a best one. -/
def CutInsert : Prop := ∀ (f : ℝ → ℝ) (I : Set ℝ) (n m : ℕ) (X : Fin m → ℝ) (lo hi a b τ : ℝ),
  Density f → 0 < n → Function.Injective X → IsClosed I → Icc lo hi ⊆ I →
  ContinuousOn f (Icc lo hi) → Rigid.LocalCut f n (draw m X) lo hi a b τ →
    ∀ (p : Knot) (e : Option Knot) (s : List Knot), Opt (mass f n) I X p e s →
      ∀ x ∈ s, ∀ y ∈ s, lo ≤ x.1 → x.1 < a → b < y.1 → y.1 < hi →
        ∃ s', Opt (mass f n) I X p e s' ∧ (τ, below X τ) ∈ s' ∧
          ∀ z : Knot, z.1 ≤ x.1 ∨ y.1 ≤ z.1 → (z ∈ s' ↔ z ∈ s)

/-! ## Noise in the Poisson model -/

/-- **The noise from a fixed point on** ((2.2) in the note), to both sides. -/
def LineBound : Prop := ∀ (f : ℝ → ℝ) (n : ℕ) (x a μ : ℝ), Density f → 0 ≤ a → 0 < μ → μ ≤ 1 →
  poissonSample (law f) n {w | ∃ y, x ≤ y ∧ a + μ * (mass f n y - mass f n x) ≤
    |(countIn (Ico x y) w : ℝ) - (mass f n y - mass f n x)|} ≤
      ENNReal.ofReal (2 * Real.exp (-(μ * a))) ∧
  poissonSample (law f) n {w | ∃ y, y ≤ x ∧ a + μ * (mass f n x - mass f n y) ≤
    |(countIn (Ico y x) w : ℝ) - (mass f n x - mass f n y)|} ≤
      ENNReal.ofReal (2 * Real.exp (-(μ * a)))

/-- **The envelope** (Q2) in the Poisson model, with a bound that is a function of the data in
`[a,b]`. (Take the bound of `Envelope.envelopeNear`, and fix the data outside of `[a,b]` such that
the sixth moment of the rest is not above the mean.) -/
def PoissonEnvelope : Prop := ∃ C : ℝ, 0 < C ∧ ∀ (f : ℝ → ℝ) (n : ℕ) (φ S a b : ℝ), Density f →
  0 < n → a < b → 0 < φ → 0 < S → S * (b - a) ≤ 8 * φ →
    (∀ x ∈ Icc a b, φ / 4 ≤ f x ∧ f x ≤ φ) →
    (∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |f x - f y| ≤ S * |x - y|) →
      ∃ Y : Batch → ℝ, Measurable[countField (Icc a b)] Y ∧ (∀ w, 0 ≤ Y w) ∧
        MemLp Y 6 (poissonSample (law f) n) ∧
        ∫ w, Y w ^ 2 ∂poissonSample (law f) n ≤ C * (1 + Zone.units n φ S a b) * (n * φ * (b - a)) ∧
        (1 ≤ n * φ * (b - a) → ∫ w, Y w ^ 6 ∂poissonSample (law f) n ≤
          (C * (1 + Zone.units n φ S a b) * (n * φ * (b - a))) ^ 3) ∧
        ∀ᵐ w ∂poissonSample (law f) n, ∀ I : Set ℝ, Icc a b ⊆ I → ∀ p e s,
          Opt (mass f n) I w.2 p e s → (inside (Icc a b) s : ℝ) ≤ Y w

/-! ## Slowly varying `t f(t)` -/

/-- On `I`, a part of `[0,∞)`, `f` is positive and falls at least like `t^(-7/8)` and at most like
`t^(-9/8)`. So `t f(t)` changes at most by the factor `2^(1/8)` if `t` is doubled ((6.1) in the
note), and for `[T,2T] ⊆ I` this shell is one zone: `Zone.IsZone f (f T) (f T / (5 T)) T (2 T)`.
-/
structure Slow (f : ℝ → ℝ) (I : Set ℝ) : Prop where
  nonneg : ∀ x ∈ I, 0 ≤ x
  interval : I.OrdConnected
  pos : ∀ x ∈ I, 0 < x → 0 < f x
  fall : ∀ x ∈ I, ∀ y ∈ I, 0 < x → x ≤ y → f y * y ^ (7 / 8 : ℝ) ≤ f x * x ^ (7 / 8 : ℝ)
  rise : ∀ x ∈ I, ∀ y ∈ I, 0 < x → x ≤ y → f x * x ^ (9 / 8 : ℝ) ≤ f y * y ^ (9 / 8 : ℝ)

/-- `λ(x) = x n f(x)`, of the order of the number of observations between `x` and `2x`. -/
def lam (f : ℝ → ℝ) (n : ℕ) (x : ℝ) : ℝ := x * (n * f x)

/-- **The knot in a sparse block** (Lemma 6 of
`oracle/notes/tame-variance-soft.md`). In the block `[x₁,x₂]`
`λ ≤ L`. It has one observation `τ`, with at least the mass `G` between `x₁` and `τ`, and
`x₂ ≥ A τ`. The guards say that there are not too many observations in any interval next to the
block. Then `τ` is a knot of every best list over the block, with the count to the right. -/
def SparseKnot : Prop := ∀ L B : ℝ, 0 < L → 0 ≤ B → ∃ G A : ℝ, 1 ≤ G ∧ 2 ≤ A ∧
  ∀ (f : ℝ → ℝ) (I : Set ℝ) (n m : ℕ) (X : Fin m → ℝ) (x₁ x₂ : ℝ) (i : Fin m), Density f →
    Slow f I → Function.Injective X → x₁ ∈ I → x₂ ∈ I → 0 < x₁ →
    (∀ x ∈ Icc x₁ x₂, lam f n x ≤ L) → X i ∈ Ioo x₁ x₂ → (∀ j, X j ∈ Icc x₁ x₂ → j = i) →
    G ≤ mass f n (X i) - mass f n x₁ → A * X i ≤ x₂ →
    (∀ l ∈ I, l ≤ x₁ → (below X x₁ : ℝ) - below X l ≤ 3 / 2 * (mass f n x₁ - mass f n l) + B) →
    (∀ r ∈ I, x₂ ≤ r → (upto X r : ℝ) - upto X x₂ ≤ 2 * (mass f n r - mass f n x₂) + B) →
      ∀ (p : Knot) (e : Option Knot) (s : List Knot), Opt (mass f n) I X p e s → p.1 ≤ x₁ →
        (∀ q ∈ e, x₂ ≤ q.1) → (e = none → ¬ BddAbove I) → (X i, upto X (X i)) ∈ s

/-! ## Cells -/

/-- Each best list from `p` to `e` can be changed into a best one with the knot `z`, and the
number of bins changes by at most `M`. -/
def Passes (V : ℝ → ℝ) (I : Set ℝ) (X : Fin m → ℝ) (p : Knot) (e : Option Knot) (z : Knot)
    (M : ℝ) : Prop := ∀ s, Opt V I X p e s → ∃ s', Opt V I X p e s' ∧ z ∈ s' ∧
  |((contents s').length : ℝ) - (contents s).length| ≤ M

/-- **The cell `[c,d]` for one sample**, (S1) in the note. If it is good, there are a knot `z`
near its left end and a knot `z'` near its right end that all best lists over the cell can take.
There are at most `M` bins between `c` and `z`, and between `z'` and `d`. If it is not good, there
are at most `M` bins in the cell. (In a sparse block `z = z'`.) -/
structure Site (V : ℝ → ℝ) (I : Set ℝ) (X : Fin m → ℝ) (c d : ℝ) (good : Prop) (M : ℝ) :
    Prop where
  shared : good → ∃ z ∈ Gap.knots I X, ∃ z' ∈ Gap.knots I X, z.1 ∈ Ioo c d ∧ z'.1 ∈ Ioo c d ∧
    (∀ (p : Knot) (e : Option Knot), p.1 ≤ c → (∀ q ∈ e, d ≤ q.1) → (e = none → ¬ BddAbove I) →
      Passes V I X p e z M ∧ Passes V I X p e z' M) ∧
    ∀ p e s, Opt V I X p e s →
      (inside (Icc c z.1) s : ℝ) ≤ M ∧ (inside (Icc z'.1 d) s : ℝ) ≤ M
  all : ¬ good → ∀ p e s, Opt V I X p e s → (inside (Icc c d) s : ℝ) ≤ M

/-- **The size of a cell.** `M` is of the order of the root of the mass of the cell in `L³`, and
so is the count of the problem on the cell, minus its mean, in `L²`. (On the bad event of a dense
cell `M` is larger, but this event is rare.) -/
structure CellSize (f : ℝ → ℝ) (n : ℕ) (I : Set ℝ) (c d C : ℝ) (S : Set Batch) (M : Batch → ℝ) :
    Prop where
  meas : Measurable[countField I] M
  nonneg : ∀ w, 0 ≤ M w
  memLp : MemLp M 3 (poissonSample (law f) n)
  cube : ∫ w, M w ^ 3 ∂poissonSample (law f) n ≤ C * (1 + (mass f n d - mass f n c)) ^ (3 / 2 : ℝ)
  var : ∀ win, IsWin win →
    Var[win f n c d; poissonSample (law f) n] ≤ C * (1 + (mass f n d - mass f n c))
  site : ∀ᵐ w ∂poissonSample (law f) n, Site (mass f n) I w.2 c d (w ∈ S) (M w)

/-- **The good event of a cell depends mostly on the data near the cell**, (S2) in the note. `S`
is an event of the data in `I`. For `l ≤ c/2` and `r ≥ 2d` there is an event of the data in
`[l,r]` with a fixed probability that implies `S` up to a small probability. -/
structure CellNear (f : ℝ → ℝ) (n : ℕ) (I : Set ℝ) (c d C κ p₀ : ℝ) (S : Set Batch) : Prop where
  event : MeasurableSet[countField I] S
  near : ∀ l ∈ I, ∀ r ∈ I, 2 * l ≤ c → 2 * d ≤ r → ∃ S' : Set Batch,
    MeasurableSet[countField (Icc l r)] S' ∧ p₀ ≤ (poissonSample (law f) n).real S' ∧
    (poissonSample (law f) n).real (S' \ S) ≤
      C * (Real.exp (-(κ * (mass f n c - mass f n l))) +
        Real.exp (-(κ * (mass f n r - mass f n d))))

/-- **An interval with a bounded mass**, without a good event. `M` is the number of observations. -/
def SmallCell : Prop := ∀ M₀ : ℝ, ∃ C : ℝ, 0 < C ∧ ∀ (f : ℝ → ℝ) (I : Set ℝ) (n : ℕ) (c d : ℝ),
  Density f → Slow f I → 0 < n → c ∈ I → d ∈ I → 0 < c → c < d →
    mass f n d - mass f n c ≤ M₀ → ∃ M, CellSize f n I c d C ∅ M

/-- `[c,d]` is a dyadic shell with `λ ≥ L` somewhere, and at most the mass `M₀` on both sides. -/
def IsDense (f : ℝ → ℝ) (n : ℕ) (L M₀ c d : ℝ) : Prop := ∃ T : ℝ, c ≤ T ∧ 2 * T ≤ d ∧
  (∃ x ∈ Icc T (2 * T), L ≤ lam f n x) ∧ mass f n T - mass f n c ≤ M₀ ∧
    mass f n d - mass f n (2 * T) ≤ M₀

/-- `λ ≤ L` on `[c,d]`, and the mass is between `M₀` and `2 M₀`. -/
def IsSparse (f : ℝ → ℝ) (n : ℕ) (L M₀ c d : ℝ) : Prop := (∀ x ∈ Icc c d, lam f n x ≤ L) ∧
  M₀ ≤ mass f n d - mass f n c ∧ mass f n d - mass f n c ≤ 2 * M₀

/-- **Dense cells.** With `K` units in the shell, the good event asks for two cuts, each between two
stretches of `K^(1/8)` units, near the two ends of the shell, and for `Long.Tame` on all of `I`
for the stretches next to them, with `3/4` (and with `1/2` on `[l,r]` in the event `S'`). See
`Long.tame`, `Long.tame_far`, `Long.Tame.gain` and `Long.Tame.last` in `LongMonoMain.lean`. -/
def DenseCell : Prop := ∃ L : ℝ, 1 ≤ L ∧ ∀ M₀ : ℝ, ∃ C κ p₀ : ℝ, 0 < C ∧ 0 < κ ∧ 0 < p₀ ∧
  ∀ (f : ℝ → ℝ) (I : Set ℝ) (n : ℕ) (c d : ℝ), Density f → Slow f I → IsClosed I → 0 < n → c ∈ I →
    d ∈ I → 0 < c → IsDense f n L M₀ c d →
      ∃ S M, CellSize f n I c d C S M ∧ CellNear f n I c d C κ p₀ S

/-- **Sparse cells.** The good event is that of `SparseKnot`, and `M` is the number of
observations. -/
def SparseCell : Prop := ∀ L : ℝ, 1 ≤ L → ∃ M₀ C κ p₀ : ℝ, L ≤ M₀ ∧ 0 < C ∧ 0 < κ ∧ 0 < p₀ ∧
  ∀ (f : ℝ → ℝ) (I : Set ℝ) (n : ℕ) (c d : ℝ), Density f → Slow f I → IsClosed I → 0 < n → c ∈ I →
    d ∈ I → 0 < c → IsSparse f n L M₀ c d →
      ∃ S M, CellSize f n I c d C S M ∧ CellNear f n I c d C κ p₀ S

/-! ## The row -/

/-- The mass of the cell `j` grows slowly with its distance from either end of the row. -/
def Grows (f : ℝ → ℝ) (n : ℕ) (C : ℝ) (N : ℕ) (y : ℕ → ℝ) : Prop := ∀ j < N,
  mass f n (y (j + 1)) - mass f n (y j) ≤ C * (1 + lam f n (y 0)) * 2 ^ ((j : ℝ) / 8) ∧
  mass f n (y (j + 1)) - mass f n (y j) ≤
    C * (1 + lam f n (y N)) * 2 ^ (((N - 1 - j : ℕ) : ℝ) / 8)

/-- **The interval as a row of cells**, by dyadic shells. Runs of shells with `λ < L` and with at
least the mass `M₀` are divided into sparse cells. A shorter run is joined to the dense shell
before it, and the first one to the dense shell after it. If there is no dense shell and the mass
is small, there is nothing to divide. -/
def Division : Prop := ∀ L M₀ : ℝ, 1 ≤ L → L ≤ M₀ → ∃ C : ℝ, 0 < C ∧
  ∀ (f : ℝ → ℝ) (I : Set ℝ) (n : ℕ) (i j : ℤ), Density f → Slow f I → 0 < n → i < j →
    Icc (2 ^ i) (2 ^ j) ⊆ I → mass f n (2 ^ j) - mass f n (2 ^ i) ≤ C ∨
      ∃ (N : ℕ) (y : ℕ → ℝ), y 0 = 2 ^ i ∧ y N = 2 ^ j ∧ Grows f n C N y ∧
        ∀ k < N, 2 * y k ≤ y (k + 1) ∧ 1 / 2 ≤ mass f n (y (k + 1)) - mass f n (y k) ∧
          (IsDense f n L M₀ (y k) (y (k + 1)) ∨ IsSparse f n L M₀ (y k) (y (k + 1)))

/-- **Runs of bad cells.** The events `S j` have approximations by events of the data within `q`
cells, with a probability of at least `p₀` and an error that is exponential in `q`. Then all
events in a run of `u` cells fail with probability at most `C' exp (-c' √u)`. -/
def RunBound : Prop := ∀ C κ p₀ : ℝ, 0 < C → 0 < κ → 0 < p₀ → ∃ C' c' : ℝ, 0 < C' ∧ 0 < c' ∧
  ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ] (n N : ℕ) (y : ℕ → ℝ) (S : ℕ → Set Batch),
    (∀ j < N, y j < y (j + 1)) → (∀ j < N, MeasurableSet (S j)) →
    (∀ q j : ℕ, 1 ≤ q → q ≤ j → j + q < N → ∃ S' : Set Batch,
      MeasurableSet[countField (Icc (y (j - q)) (y (j + q + 1)))] S' ∧
      p₀ ≤ (poissonSample μ n).real S' ∧
      (poissonSample μ n).real (S' \ S j) ≤ C * Real.exp (-(κ * q))) →
    ∀ i j : ℕ, i ≤ j → j ≤ N → (poissonSample μ n).real {w | ∀ k ∈ Finset.Ico i j, w ∉ S k} ≤
      C' * Real.exp (-(c' * √(j - i : ℕ)))

/-- **A row of cells.** -/
structure Row (f : ℝ → ℝ) (n : ℕ) (I : Set ℝ) (C c : ℝ) (N : ℕ) (y : ℕ → ℝ) (S : ℕ → Set Batch)
    (M : ℕ → Batch → ℝ) : Prop where
  pos : 0 < y 0
  mem : ∀ j ≤ N, y j ∈ I
  step : ∀ j < N, 2 * y j ≤ y (j + 1)
  few : N ≤ C * (1 + (mass f n (y N) - mass f n (y 0)))
  grows : Grows f n C N y
  event : ∀ j < N, MeasurableSet[countField I] (S j)
  size : ∀ j < N, CellSize f n I (y j) (y (j + 1)) C (S j) (M j)
  run : ∀ i j : ℕ, i ≤ j → j ≤ N →
    (poissonSample (law f) n).real {w | ∀ k ∈ Finset.Ico i j, w ∉ S k} ≤
      C * Real.exp (-(c * √(j - i : ℕ)))

/-- **Every interval between two powers of 2 is a row**, with absolute constants. -/
def RowGoal : Prop := ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (f : ℝ → ℝ) (I : Set ℝ) (n : ℕ) (i j : ℤ),
  Density f → Slow f I → IsClosed I → 0 < n → i < j → Icc (2 ^ i) (2 ^ j) ⊆ I →
    ∃ N y S M, y 0 = 2 ^ i ∧ y N = 2 ^ j ∧ Row f n I C c N y S M

/-! ## The variance -/

/-- All cells strictly between the place `y i` and the cell `j` are bad. -/
def Clear (G : Set ℕ) (i j : ℕ) : Prop :=
  (∀ k, i ≤ k → k < j → k ∉ G) ∧ ∀ k, j < k → k < i → k ∉ G

/-- The least count (`ext = sInf`) or the greatest one (`ext = sSup`) between `a` and `b`. -/
def extreme (ext : Set ℕ → ℕ) (V : ℝ → ℝ) (I : Set ℝ) (X : Fin m → ℝ) (a b : ℝ) : ℝ :=
  ext (counts V I X (a, below X a) (some (b, below X b)))

/-- **A cut at a fixed place changes the count only near this place**, for one sample. `G` is the
set of good cells. -/
def RowCut : Prop := ∀ (f : ℝ → ℝ) (I : Set ℝ) (n m : ℕ) (X : Fin m → ℝ) (N : ℕ) (y : ℕ → ℝ)
  (G : Set ℕ) (M : ℕ → ℝ) (ext : Set ℕ → ℕ), Density f → 0 < n → Function.Injective X →
  IsClosed I → I.OrdConnected → (ext = sInf ∨ ext = sSup) → (∀ j ≤ N, y j ∈ I) →
  (∀ j < N, y j < y (j + 1)) → (∀ j < N, 0 ≤ M j) →
  (∀ j < N, Site (mass f n) I X (y j) (y (j + 1)) (j ∈ G) (M j)) →
    ∀ s i t : ℕ, s ≤ i → i ≤ t → t ≤ N →
      |extreme ext (mass f n) I X (y s) (y t) - extreme ext (mass f n) I X (y s) (y i) -
        extreme ext (mass f n) I X (y i) (y t)| ≤
          4 * ∑ j ∈ Finset.Ico s t, open Classical in if Clear G i j then M j + 1 else 0

/-- **Efron and Stein with cuts** (Lemma 2 in the note). `Φ i j` is a statistic of the data in the
cells `i, …, j-1`. Only one sample occurs. -/
def EfronCuts : Prop := ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ] (n N : ℕ) (y : ℕ → ℝ)
  (Φ : ℕ → ℕ → Batch → ℝ), (∀ j < N, y j < y (j + 1)) → (∀ i, Φ i i = 0) →
  (∀ i j, i ≤ j → j ≤ N → Measurable[countField (Ico (y i) (y j))] (Φ i j) ∧
    MemLp (Φ i j) 2 (poissonSample μ n)) →
    Var[Φ 0 N; poissonSample μ n] ≤ 6 * ∑ i ∈ Finset.range N,
      (Var[Φ i (i + 1); poissonSample μ n] +
        ∫ w, (Φ 0 N w - Φ 0 i w - Φ i N w) ^ 2 ∂poissonSample μ n +
        ∫ w, (Φ i N w - Φ i (i + 1) w - Φ (i + 1) N w) ^ 2 ∂poissonSample μ n)

/-- **The variance of the count of a row.** -/
def RowVar : Prop := ∀ C c : ℝ, 0 < C → 0 < c → ∃ C' : ℝ, 0 < C' ∧
  ∀ (f : ℝ → ℝ) (I : Set ℝ) (n N : ℕ) (y : ℕ → ℝ) (S : ℕ → Set Batch) (M : ℕ → Batch → ℝ),
    Density f → Slow f I → IsClosed I → 0 < n → Row f n I C c N y S M → ∀ win, IsWin win →
      Measurable[countField I] (win f n (y 0) (y N)) ∧
      MemLp (win f n (y 0) (y N)) 2 (poissonSample (law f) n) ∧
      Var[win f n (y 0) (y N); poissonSample (law f) n] ≤
        C' * (1 + (mass f n (y N) - mass f n (y 0)))

/-! ## Arms in the coordinate `t` -/

/-- A pole at 0, or a tail at `+∞`. -/
inductive Kind
  | pole
  | tail

/-- The kind of an end. -/
def kind : End → Kind
  | .top | .bot => .tail
  | .right _ | .left _ => .pole

/-- The arm of size `2^J`, as a set of distances. -/
def Kind.arm (J : ℤ) : Kind → Set ℝ
  | .pole => Icc 0 (2 ^ J)
  | .tail => Ici (2 ^ J)

/-- The arm is cut off at `2^i`. This is the left end of what is left. -/
def Kind.lo (i J : ℤ) : Kind → ℝ
  | .pole => 2 ^ i
  | .tail => 2 ^ J

/-- The right end of what is left. -/
def Kind.hi (i J : ℤ) : Kind → ℝ
  | .pole => 2 ^ J
  | .tail => 2 ^ i

/-- **The place where the arm is cut off**, `a_n` in the report. Between a pole and `2^i` there
are of the order of `log² n` expected observations, beyond the place `2^i` in a tail at most 4. -/
def Tip (B : ℝ) (f : ℝ → ℝ) (n : ℕ) (i J : ℤ) : Kind → Prop
  | .pole => i < J ∧ (B * Real.log n) ^ 2 ≤ mass f n (2 ^ (i - 1)) ∧
      mass f n (2 ^ i) ≤ 4 * (B * Real.log n) ^ 2
  | .tail => J < i ∧ n * (law f).real (Ioi (2 ^ i)) ≤ 4

/-- **There is such a place.** -/
def TipExists : Prop := ∀ (B : ℝ) (k : Kind) (J : ℤ) (f : ℝ → ℝ), 0 < B → Density f →
  Slow f (k.arm J) → ∀ᶠ n : ℕ in atTop, ∃ i, Tip B f n i J k

/-- **All ends in the coordinate `t`.** At all critical ends the density in the coordinate `t` is
`Slow` on short arms, and the arms get as small as we like. -/
def SlowEnd : Prop := ∀ (f : ℝ → ℝ) (e : End), Density f → CurvedEnd f e → Zone.Critical f e →
  ∀ ε : ℝ, 0 < ε → ∀ᶠ J in Zone.deep e, Slow (fun t => f (Zone.pt t e)) ((kind e).arm J) ∧
    (law fun t => f (Zone.pt t e)).real ((kind e).arm J) ≤ ε

/-- **Reflection and translation.** `Zone.pt t e` is `t`, `-t`, `z + t` or `z - t`. (For the least
and the greatest count use `Gap.IsBest`: the list of knots is reversed, and the count `k` of a
knot becomes `n - k`.) -/
def ArmMove : Prop := ∀ (f : ℝ → ℝ) (D : Set ℝ) (e : End) (J : ℤ) (δ : ℝ), Density f →
  IsDomain f D → Density (fun t => f (Zone.pt t e)) ∧
  IsDomain (fun t => f (Zone.pt t e)) {t | Zone.pt t e ∈ D} ∧
  (SmallArm (fun t => f (Zone.pt t e)) {t | Zone.pt t e ∈ D}
      (fun _ X => least (fun t => f (Zone.pt t e)) {t | Zone.pt t e ∈ D} X) ((kind e).arm J) δ →
    SmallArm f D (fun _ X => least f D X) (Zone.arm e J) δ) ∧
  (SmallArm (fun t => f (Zone.pt t e)) {t | Zone.pt t e ∈ D}
      (fun _ X => greatest (fun t => f (Zone.pt t e)) {t | Zone.pt t e ∈ D} X) ((kind e).arm J) δ →
    SmallArm f D (fun _ X => greatest f D X) (Zone.arm e J) δ)

/-! ## Exactly `n` observations -/

/-- **No bin over a pole** (Lemma 7 of `oracle/notes/tame-variance-soft.md`). All best histograms
have a knot between the pole and `2^i`, whatever `f` is outside of the arm. -/
def PoleKnot : Prop := ∃ B : ℝ, 0 < B ∧ ∀ᶠ n : ℕ in atTop, ∀ (f : ℝ → ℝ) (i J : ℤ), Density f →
  Slow f (Kind.pole.arm J) → Tip B f n i J .pole → ∃ Bad : Set (Fin n → ℝ), MeasurableSet Bad ∧
    (samples f n).real Bad ≤ 1 / (n : ℝ) ^ 2 ∧ ∀ X ∉ Bad, ∀ D : Set ℝ, IsDomain f D →
      ∀ s, Gap.IsBest f D X s → ∃ z ∈ s, z.1 ∈ Icc 0 ((2 : ℝ) ^ i)

/-- The outer shell of the arm. -/
def Kind.shell (J : ℤ) : Kind → ℝ × ℝ
  | .pole => (2 ^ (J - 1), 2 ^ J)
  | .tail => (2 ^ J, 2 ^ (J + 1))

/-- The part of the arm between the place `x` and the outer end. -/
def Kind.outside (J : ℤ) (x : ℝ) : Kind → Set ℝ
  | .pole => Icc x (2 ^ J)
  | .tail => Icc (2 ^ J) x

/-- What we need at the outer end, for one sample: a knot `z` in the outer shell that all best lists
over the shell can take, and all best histograms on `D`, with at most `E` bins outside of it. -/
def Outer (f : ℝ → ℝ) (D : Set ℝ) (k : Kind) (J : ℤ) (X : Fin n → ℝ) (E : ℝ) : Prop :=
  ∃ z ∈ Gap.knots (k.arm J) X, z.1 ∈ Ioo (k.shell J).1 (k.shell J).2 ∧
    (∀ p q : Knot, p.1 ≤ (k.shell J).1 → (k.shell J).2 ≤ q.1 →
      Passes (mass f n) (k.arm J) X p (some q) z E) ∧
    (∀ p e s, Opt (mass f n) (k.arm J) X p e s → (inside (k.outside J z.1) s : ℝ) ≤ E) ∧
    ∀ s, Gap.IsBest f D X s → ∃ s', Gap.IsBest f D X s' ∧ z ∈ s' ∧
      |(inside (k.arm J) s' : ℝ) - inside (k.arm J) s| ≤ E ∧
      |((Gap.cells n s').length : ℝ) - (Gap.cells n s).length| ≤ E

/-- **The outer end of the arm**, by three stretches of `n^(1/24)` units next to it. -/
def OuterEnd : Prop := ∀ (k : Kind) (J : ℤ) (f : ℝ → ℝ) (D : Set ℝ) (δ : ℝ), Density f →
  IsDomain f D → Slow f (k.arm J) → (law f).real (k.arm J) ≤ 1 / 2 → 0 < δ → ∀ᶠ n : ℕ in atTop,
    ∃ (Bad : Set (Fin n → ℝ)) (E : (Fin n → ℝ) → ℝ), MeasurableSet Bad ∧
      (samples f n).real Bad ≤ δ / n ∧ (∀ X, 0 ≤ E X) ∧ MemLp E 2 (samples f n) ∧
      ∫ X, E X ^ 2 ∂samples f n ≤ δ * n ∧ ∀ᵐ X ∂samples f n, X ∉ Bad → Outer f D k J X (E X)

/-- **Best histograms and the count of the row.** The error is a function of the data in the arm,
plus `n` on a rare event. `B` is that of `PoleKnot`. -/
def EdgeError : Prop := ∃ B : ℝ, 0 < B ∧ ∀ C c : ℝ, 0 < C → 0 < c →
  ∀ (k : Kind) (J : ℤ) (f : ℝ → ℝ) (D : Set ℝ) (δ : ℝ), Density f → IsDomain f D →
    Slow f (k.arm J) → (law f).real (k.arm J) ≤ 1 / 2 → 0 < δ → ∀ᶠ n : ℕ in atTop, ∀ i : ℤ,
      Tip B f n i J k → ∀ N y S M, y 0 = k.lo i J → y N = k.hi i J →
        Row f n (k.arm J) C c N y S M → Both f D fun count win =>
          Close f D count (k.arm J) δ n fun X => win f n (k.lo i J) (k.hi i J) (draw n X)

/-! ## The parts fit together -/

theorem mass_sub (hf : Density f) (n : ℕ) (a b : ℝ) :
    mass f n b - mass f n a = n * ∫ t in a..b, f t := by
  rw [mass, mass, ← mul_sub, intervalIntegral.integral_interval_sub_left
    hf.integrable.intervalIntegrable hf.integrable.intervalIntegrable]

theorem mass_mono (hf : Density f) (n : ℕ) : Monotone (mass f n) := fun a b h => by
  have h1 : 0 ≤ ∫ t in a..b, f t := intervalIntegral.integral_nonneg h fun t _ => hf.nonneg t
  have h2 := mass_sub hf n a b
  have h3 : 0 ≤ (n : ℝ) * ∫ t in a..b, f t := by positivity
  linarith

/-- The loss is the total price, up to the factor `n²`. -/
theorem loss_eq (hf : Integrable f) (hn : 0 < n) :
    ∀ s : List Knot, FreeCuts.loss f n s = total (mass f n) s / (n : ℝ) ^ 2
  | [] => by simp [FreeCuts.loss, total]
  | [_] => by simp [FreeCuts.loss, total]
  | p :: q :: s => by
    have hn' : (n : ℝ) ≠ 0 := by positivity
    rw [FreeCuts.loss, total, loss_eq hf hn (q :: s), add_div]
    congr 1
    have h : mass f n q.1 - mass f n p.1 = n * ∫ t in p.1..q.1, f t := by
      rw [mass, mass, ← mul_sub, intervalIntegral.integral_interval_sub_left
        hf.intervalIntegrable hf.intervalIntegrable]
    rw [FreeCuts.binLoss, FreeCuts.height, price, h]
    rcases eq_or_ne (q.1 - p.1) 0 with h0 | h0
    · simp [h0]
    · field_simp

/-- For samples of size `n` the best lists are the best parts of histograms. -/
theorem opt_iff (hf : Integrable f) (hn : 0 < n) {X : Fin n → ℝ} {p q : Knot} {s : List Knot} :
    Opt (mass f n) D X p (some q) s ↔ Rigid.IsBest f n (Gap.knots D X) p q s := by
  have h (s : List Knot) : IsPart D X p (some q) s ↔ Rigid.IsSeg (Gap.knots D X) p q s :=
    ⟨fun h => ⟨h.chain, h.first, h.last q rfl, h.mem⟩,
      fun h => ⟨h.chain, h.first, fun r hr => by cases hr; exact h.last, h.mem⟩⟩
  have hn' : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  simp only [Opt, Rigid.IsBest, h, loss_eq hf hn, div_le_div_iff_of_pos_right hn']

theorem CellSize.mono {a b C C' : ℝ} {S : Set Batch} {M : Batch → ℝ} (hab : mass f n a ≤ mass f n b)
    (h : CellSize f n I a b C S M) (hC : C ≤ C') : CellSize f n I a b C' S M := by
  have h0 : 0 ≤ 1 + (mass f n b - mass f n a) := by linarith
  have h1 := Real.rpow_nonneg h0 (3 / 2)
  exact ⟨h.meas, h.nonneg, h.memLp, h.cube.trans (by gcongr),
    fun win hw => (h.var win hw).trans (by gcongr), h.site⟩

theorem lam_nonneg (hf : Density f) (n : ℕ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ lam f n x :=
  mul_nonneg hx (mul_nonneg n.cast_nonneg (hf.nonneg x))

theorem Grows.mono {y : ℕ → ℝ} {C C' : ℝ} (hf : Density f) (h : Grows f n C N y) (hC : C ≤ C')
    (h0 : 0 ≤ y 0) (h1 : 0 ≤ y N) : Grows f n C' N y := fun j hj => by
  have := lam_nonneg hf n h0
  have := lam_nonneg hf n h1
  obtain ⟨h2, h3⟩ := h j hj
  exact ⟨h2.trans (by gcongr), h3.trans (by gcongr)⟩

/-- **The row from its cells.** -/
theorem rowGoal_of_parts (hS : SmallCell) (hD : DenseCell) (hT : SparseCell) (hV : Division)
    (hR : RunBound) : RowGoal := by
  obtain ⟨L, hL, hD⟩ := hD
  obtain ⟨M₀, C₂, κ₂, p₂, hM, hC₂, hκ₂, hp₂, hT⟩ := hT L hL
  obtain ⟨C₁, κ₁, p₁, hC₁, hκ₁, hp₁, hD⟩ := hD M₀
  obtain ⟨C₃, hC₃, hV⟩ := hV L M₀ hL hM
  obtain ⟨C₄, hC₄, hS⟩ := hS C₃
  set κ := min κ₁ κ₂
  set C₀ := max C₁ C₂
  have hκ : 0 < κ := lt_min hκ₁ hκ₂
  have hC₀ : 0 < C₀ := lt_max_of_lt_left hC₁
  obtain ⟨C₅, c, hC₅, hc, hR⟩ := hR (2 * C₀) (κ / 2) (min p₁ p₂) (by positivity) (by positivity)
    (lt_min hp₁ hp₂)
  set C := 2 * Real.exp c + C₀ + C₃ + C₄ + C₅
  have hexp : 1 ≤ Real.exp c := Real.one_le_exp hc.le
  refine ⟨C, c, by positivity, hc, fun f I n i j hf hs hI hn hij hsub => ?_⟩
  have := hf.prob
  have hm := mass_mono hf n
  have h2 : (2 : ℝ) ^ i < 2 ^ j := zpow_lt_zpow_right₀ one_lt_two hij
  have hi : (0 : ℝ) < 2 ^ i := by positivity
  have hj : (0 : ℝ) < 2 ^ j := by positivity
  have hiI : (2 : ℝ) ^ i ∈ I := hsub (left_mem_Icc.2 h2.le)
  have hjI : (2 : ℝ) ^ j ∈ I := hsub (right_mem_Icc.2 h2.le)
  rcases hV f I n i j hf hs hn hij hsub with h | ⟨N, y, y0, yN, hg, hy⟩
  · -- one cell
    obtain ⟨M, hM⟩ := hS f I n _ _ hf hs hn hiI hjI hi h2 h
    let y : ℕ → ℝ := fun k => if k = 0 then 2 ^ i else 2 ^ j
    have h3 := hm h2.le
    have h4 := lam_nonneg hf n hi.le
    have h5 := lam_nonneg hf n hj.le
    refine ⟨1, y, fun _ => ∅, fun _ => M, rfl, rfl, ⟨hi, fun k _ => ?_, fun k hk => ?_, ?_,
      fun k hk => ?_, fun _ _ => @MeasurableSet.empty _ (countField I), fun k hk => ?_,
      fun a b hab hb => ?_⟩⟩
    · by_cases hk : k = 0
      · simpa [y, hk] using hiI
      · simpa [y, hk] using hjI
    · obtain rfl : k = 0 := by omega
      change 2 * (2 : ℝ) ^ i ≤ 2 ^ j
      rw [← zpow_one_add₀ two_ne_zero]
      exact zpow_le_zpow_right₀ one_le_two (by omega)
    · change ((1 : ℕ) : ℝ) ≤ C * (1 + (mass f n (2 ^ j) - mass f n (2 ^ i)))
      have h6 : 1 ≤ C := by simp only [C]; linarith
      push_cast
      nlinarith
    · obtain rfl : k = 0 := by omega
      have h6 : C₃ ≤ C := by simp only [C]; linarith
      change mass f n (2 ^ j) - mass f n (2 ^ i) ≤ C * (1 + lam f n (2 ^ i)) * _ ∧
        mass f n (2 ^ j) - mass f n (2 ^ i) ≤ C * (1 + lam f n (2 ^ j)) * _
      simp only [Nat.cast_zero, zero_div, Real.rpow_zero, mul_one, Nat.sub_self]
      constructor <;> nlinarith
    · obtain rfl : k = 0 := by omega
      exact hM.mono h3 (by simp only [C]; linarith)
    · have h6 : √((b - a : ℕ) : ℝ) ≤ 1 := by
        rw [Real.sqrt_le_one]
        exact_mod_cast (by omega : b - a ≤ 1)
      refine measureReal_le_one.trans ?_
      calc (1 : ℝ) = Real.exp c * Real.exp (-(c * 1)) := by rw [← Real.exp_add]; simp
        _ ≤ C * Real.exp (-(c * √((b - a : ℕ) : ℝ))) := by
          gcongr
          simp only [C]; linarith
  · -- many cells
    have hstep (k) (hk : k < N) : 2 * y k ≤ y (k + 1) := (hy k hk).1
    have hpos : ∀ k ≤ N, 0 < y k := by
      intro k
      induction k with
      | zero => intro _; rw [y0]; exact hi
      | succ k ih => intro hk; linarith [ih (by omega), hstep k hk]
    have hlt (k) (hk : k < N) : y k < y (k + 1) := by linarith [hpos k hk.le, hstep k hk]
    have hmono : ∀ a b, a ≤ b → b ≤ N → y a ≤ y b := by
      intro a b hab
      induction b, hab using Nat.le_induction with
      | base => intro _; exact le_rfl
      | succ b _ ih => intro hb; exact (ih (by omega)).trans (hlt b hb).le
    have hmem (k) (hk : k ≤ N) : y k ∈ I := hsub
      ⟨y0 ▸ hmono 0 k (Nat.zero_le k) hk, yN ▸ hmono k N hk le_rfl⟩
    have hsum : ∀ a b, a ≤ b → b ≤ N → ((b - a : ℕ) : ℝ) / 2 ≤ mass f n (y b) - mass f n (y a) := by
      intro a b hab
      induction b, hab using Nat.le_induction with
      | base => intro _; simp
      | succ b hab ih =>
        intro hb
        rw [Nat.succ_sub hab]
        push_cast
        linarith [ih (by omega), (hy b hb).2.1]
    have cell (k) : ∃ S M, k < N → CellSize f n I (y k) (y (k + 1)) C₀ S M ∧
        (CellNear f n I (y k) (y (k + 1)) C₁ κ₁ p₁ S ∨
          CellNear f n I (y k) (y (k + 1)) C₂ κ₂ p₂ S) := by
      by_cases hk : k < N
      · have hle := hm (hlt k hk).le
        rcases (hy k hk).2.2 with h | h
        · obtain ⟨S, M, h3, h4⟩ := hD f I n _ _ hf hs hI hn (hmem k hk.le) (hmem _ hk)
            (hpos k hk.le) h
          exact ⟨S, M, fun _ => ⟨h3.mono hle (le_max_left _ _), .inl h4⟩⟩
        · obtain ⟨S, M, h3, h4⟩ := hT f I n _ _ hf hs hI hn (hmem k hk.le) (hmem _ hk)
            (hpos k hk.le) h
          exact ⟨S, M, fun _ => ⟨h3.mono hle (le_max_right _ _), .inr h4⟩⟩
      · exact ⟨∅, 0, fun h => absurd h hk⟩
    choose S M hSM using cell
    have hev (k) (hk : k < N) : MeasurableSet[countField I] (S k) := by
      rcases (hSM k hk).2 with h | h
      exacts [h.event, h.event]
    refine ⟨N, y, S, M, y0, yN, ⟨y0 ▸ hi, hmem, hstep, ?_, ?_, hev, fun k hk =>
      (hSM k hk).1.mono (hm (hlt k hk).le) (by simp only [C]; linarith), fun a b hab hb => ?_⟩⟩
    · have h3 := hsum 0 N (Nat.zero_le N) le_rfl
      have h4 := hm (hmono 0 N (Nat.zero_le N) le_rfl)
      have h5 : 2 ≤ C := by simp only [C]; linarith
      rw [Nat.sub_zero] at h3
      nlinarith
    · exact hg.mono hf (by simp only [C]; linarith) (hpos 0 (Nat.zero_le N)).le (hpos N le_rfl).le
    · refine (hR (law f) n N y S hlt (fun k hk => OracleCount.CLT.countField_le _ _ (hev k hk)) ?_
        a b hab hb).trans ?_
      · intro q k hq hqk hk
        have h3 : 2 * y (k - q) ≤ y k := by
          have h4 := hstep (k - 1) (by omega)
          rw [Nat.sub_add_cancel (hq.trans hqk)] at h4
          linarith [hmono (k - q) (k - 1) (by omega) (by omega)]
        have h4 : 2 * y (k + 1) ≤ y (k + q + 1) :=
          (hstep (k + 1) (by omega)).trans (hmono _ _ (by omega) (by omega))
        have h5 := hsum (k - q) k (by omega) (by omega)
        have h6 := hsum (k + 1) (k + q + 1) (by omega) (by omega)
        rw [Nat.sub_sub_self hqk] at h5
        rw [show k + q + 1 - (k + 1) = q by omega] at h6
        have key {C' κ' p' : ℝ} (hC' : C' ≤ C₀) (h0 : 0 < C') (hκ' : κ ≤ κ') (hp' : min p₁ p₂ ≤ p')
            (h : CellNear f n I (y k) (y (k + 1)) C' κ' p' (S k)) : ∃ S' : Set Batch,
            MeasurableSet[countField (Icc (y (k - q)) (y (k + q + 1)))] S' ∧
            min p₁ p₂ ≤ (poissonSample (law f) n).real S' ∧
            (poissonSample (law f) n).real (S' \ S k) ≤ 2 * C₀ * Real.exp (-(κ / 2 * q)) := by
          obtain ⟨S', a1, a2, a3⟩ := h.near _ (hmem (k - q) (by omega)) _
            (hmem (k + q + 1) (by omega)) h3 h4
          refine ⟨S', a1, hp'.trans a2, a3.trans ?_⟩
          have b1 {v : ℝ} (hv : (q : ℝ) / 2 ≤ v) :
              Real.exp (-(κ' * v)) ≤ Real.exp (-(κ / 2 * q)) := by
            refine Real.exp_le_exp.2 (neg_le_neg ?_)
            calc κ / 2 * q = κ * (q / 2) := by ring
              _ ≤ κ' * v := mul_le_mul hκ' hv (by positivity) (hκ.le.trans hκ')
          calc _ ≤ C₀ * (Real.exp (-(κ / 2 * q)) + Real.exp (-(κ / 2 * q))) := by
                exact mul_le_mul hC' (add_le_add (b1 h5) (b1 h6)) (by positivity) hC₀.le
            _ = _ := by ring
        rcases (hSM k (by omega)).2 with h | h
        · exact key (le_max_left _ _) hC₁ (min_le_left _ _) (min_le_left _ _) h
        · exact key (le_max_right _ _) hC₂ (min_le_right _ _) (min_le_right _ _) h
      · gcongr
        simp only [C]; linarith

/-- One end in the coordinate `t`. -/
theorem exists_smallArm {C C' c B ε δ : ℝ} {k : Kind} {J : ℤ} (hf : Density f) (hC' : 0 < C')
    (hδ : 0 < δ) (h1 : (law f).real (k.arm J) ≤ 1 / 2) (h2 : (law f).real (k.arm J) ≤ ε)
    (hε : C' * ε ≤ δ / 2) (hT : ∀ᶠ n : ℕ in atTop, ∃ i, Tip B f n i J k)
    (hR : ∀ (n : ℕ) (i j : ℤ), 0 < n → i < j → Icc (2 ^ i) (2 ^ j) ⊆ k.arm J →
      ∃ N y S M, y 0 = 2 ^ i ∧ y N = 2 ^ j ∧ Row f n (k.arm J) C c N y S M)
    (hV : ∀ (n N : ℕ) (y : ℕ → ℝ) (S : ℕ → Set Batch) (M : ℕ → Batch → ℝ), 0 < n →
      Row f n (k.arm J) C c N y S M → ∀ win, IsWin win →
        Measurable[countField (k.arm J)] (win f n (y 0) (y N)) ∧
        MemLp (win f n (y 0) (y N)) 2 (poissonSample (law f) n) ∧
        Var[win f n (y 0) (y N); poissonSample (law f) n] ≤
          C' * (1 + (mass f n (y N) - mass f n (y 0))))
    (hE : ∀ᶠ n : ℕ in atTop, ∀ i : ℤ, Tip B f n i J k → ∀ N y S M, y 0 = k.lo i J → y N = k.hi i J →
      Row f n (k.arm J) C c N y S M → Both f D fun count win =>
        Close f D count (k.arm J) δ n fun X => win f n (k.lo i J) (k.hi i J) (draw n X)) :
    Both f D fun count _ => SmallArm f D count (k.arm J) δ := by
  have hmeas : MeasurableSet (k.arm J) := by
    cases k
    exacts [measurableSet_Icc, measurableSet_Ici]
  -- the row that belongs to a tip
  have row {n : ℕ} (hn : 0 < n) {i : ℤ} (hi : Tip B f n i J k) : k.lo i J ≤ k.hi i J ∧
      Icc (k.lo i J) (k.hi i J) ⊆ k.arm J ∧ ∃ N y S M, y 0 = k.lo i J ∧ y N = k.hi i J ∧
        Row f n (k.arm J) C c N y S M := by
    have hi0 : (0 : ℝ) < 2 ^ i := by positivity
    cases k with
    | pole =>
      have a1 : Icc ((2 : ℝ) ^ i) (2 ^ J) ⊆ Kind.pole.arm J := Icc_subset_Icc_left hi0.le
      exact ⟨zpow_le_zpow_right₀ one_le_two hi.1.le, a1, hR n i J hn hi.1 a1⟩
    | tail =>
      have a1 : Icc ((2 : ℝ) ^ J) (2 ^ i) ⊆ Kind.tail.arm J := Icc_subset_Ici_self
      exact ⟨zpow_le_zpow_right₀ one_le_two hi.1.le, a1, hR n J i hn hi.1 a1⟩
  have key {win count} (hw : IsWin win) (h3 : ∀ᶠ n : ℕ in atTop, ∀ i : ℤ, Tip B f n i J k →
      ∀ N y S M, y 0 = k.lo i J → y N = k.hi i J → Row f n (k.arm J) C c N y S M →
        Close f D count (k.arm J) δ n fun X => win f n (k.lo i J) (k.hi i J) (draw n X)) :
      SmallArm f D count (k.arm J) δ := by
    refine ⟨k.arm J, hmeas, h1, ?_⟩
    filter_upwards [hT, h3, eventually_gt_atTop 0,
      tendsto_natCast_atTop_atTop.eventually_ge_atTop (2 * C' / δ)] with n ⟨i, hi⟩ h3 hn hnC
    obtain ⟨b1, b2, N, y, S, M, y0, yN, hrow⟩ := row hn hi
    obtain ⟨c1, c2, c3⟩ := hV n N y S M hn hrow win hw
    rw [y0, yN] at c1 c2 c3
    refine ⟨_, c1, c2, c3.trans ?_, h3 i hi N y S M y0 yN hrow⟩
    have d1 : mass f n (k.hi i J) - mass f n (k.lo i J) ≤ n * ε := by
      rw [mass_sub hf, intervalIntegral.integral_of_le b1]
      gcongr
      have := hf.prob
      have h4 : (law f).real (Ioc (k.lo i J) (k.hi i J)) =
          ∫ x in Ioc (k.lo i J) (k.hi i J), f x := by
        rw [measureReal_def, law, withDensity_apply _ measurableSet_Ioc,
          ← ofReal_integral_eq_lintegral_ofReal hf.integrable.integrableOn (ae_of_all _ hf.nonneg),
          ENNReal.toReal_ofReal (integral_nonneg hf.nonneg)]
      rw [← h4]
      exact (measureReal_mono (Ioc_subset_Icc_self.trans b2)).trans h2
    rw [div_le_iff₀ hδ] at hnC
    have hn' : (0 : ℝ) ≤ n := n.cast_nonneg
    calc _ ≤ C' * (1 + n * ε) := by gcongr
      _ = C' + (C' * ε) * n := by ring
      _ ≤ n * δ / 2 + δ / 2 * n := by gcongr; linarith
      _ = δ * n := by ring
  exact ⟨key (.inl rfl) (hE.mono fun n h i a N y S M b c d => (h i a N y S M b c d).1),
    key (.inr rfl) (hE.mono fun n h i a N y S M b c d => (h i a N y S M b c d).2)⟩

/-- **Critical ends from the parts.** -/
theorem armCritical_of_parts (hA : ArmMove) (hS : SlowEnd) (hT : TipExists) (hR : RowGoal)
    (hV : RowVar) (hE : EdgeError) : Zone.ArmCritical := by
  obtain ⟨C, c, hC, hc, hR⟩ := hR
  obtain ⟨C', hC', hV⟩ := hV C c hC hc
  obtain ⟨B, hB, hE⟩ := hE
  intro f D hf hD e he hcrit δ hδ
  set ε := min (1 / 2) (δ / (2 * C'))
  have hε : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε' : C' * ε ≤ δ / 2 := by
    calc C' * ε ≤ C' * (δ / (2 * C')) := by gcongr; exact min_le_right _ _
      _ = δ / 2 := by field_simp
  have key : ∀ᶠ J in Zone.deep e, Both f D fun count _ => SmallArm f D count (Zone.arm e J) δ := by
    filter_upwards [hS f e hf.density he hcrit ε hε] with J ⟨h1, h2⟩
    obtain ⟨g1, g2, g3, g4⟩ := hA f D e J δ hf.density hD
    have hI : IsClosed ((kind e).arm J) := by
      cases kind e
      exacts [isClosed_Icc, isClosed_Ici]
    have h3 := exists_smallArm g1 hC' hδ (h2.trans (min_le_left _ _)) h2 hε'
      (hT B _ J _ hB g1 h1) (fun n i j hn hij h => hR _ _ n i j g1 h1 hI hn hij h)
      (fun n N y S M hn h => hV _ _ n N y S M g1 h1 hI hn h)
      (hE C c hC hc _ J _ _ δ g1 g2 h1 (h2.trans (min_le_left _ _)) hδ)
    exact ⟨g3 h3.1, g4 h3.2⟩
  exact ⟨(Zone.tendsto_pt e).frequently (key.mono fun J h => h.1).frequently,
    (Zone.tendsto_pt e).frequently (key.mono fun J h => h.2).frequently⟩

end TameBins.Edge
