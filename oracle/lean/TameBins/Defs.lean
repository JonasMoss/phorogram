module

public import FreeCuts.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.PosLog

/-!
# Densities with finitely many pieces, and their best histograms

One set of definitions for bounded intervals, half-lines and the line. A histogram is a finite list
of knots in the interval `D`, a knot being a place and the number of observations to its left. The
first knot has the number 0 and the last one the number `n`. Outside the knots the histogram is zero.
An empty bin costs nothing, so on [0,1] it does not matter whether 0 and 1 are knots.

On the line a least loss need not be attained: a bin may want to be infinitely long. So a count
belongs to the best histograms if it occurs arbitrarily close to the least loss.
-/

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace TameBins
open FreeCuts (Knot below upto loss)

variable {n : ℕ}

/-! ## Histograms -/

/-- The knots of a histogram of the sample `X` with bins in `D`. -/
structure IsHist (D : Set ℝ) (X : Fin n → ℝ) (s : List Knot) : Prop where
  chain : s.IsChain fun p q => p.1 < q.1 ∧ p.2 ≤ q.2
  first : ∃ p, s.head? = some p ∧ p.2 = 0
  last : ∃ q, s.getLast? = some q ∧ q.2 = n
  place : ∀ p ∈ s, p.1 ∈ D
  count : ∀ p ∈ s, below X p.1 ≤ p.2 ∧ p.2 ≤ upto X p.1

/-- The numbers of observations in the occupied bins, from left to right. -/
def contents : List Knot → List ℕ
  | p :: q :: s => if p.2 < q.2 then (q.2 - p.2) :: contents (q :: s) else contents (q :: s)
  | _ => []

/-- The loss `∫ H² - 2 ∫ H f` is within `ε` of the least one. -/
def Near (f : ℝ → ℝ) (D : Set ℝ) (X : Fin n → ℝ) (ε : ℝ) (s : List Knot) : Prop :=
  IsHist D X s ∧ ∀ s', IsHist D X s' → loss f n s ≤ loss f n s' + ε

/-- The contents of the best histograms: the lists that occur arbitrarily close to the least loss. -/
def best (f : ℝ → ℝ) (D : Set ℝ) (X : Fin n → ℝ) : Set (List ℕ) :=
  {c | ∀ ε : ℝ, 0 < ε → ∃ s, Near f D X ε s ∧ contents s = c}

/-- The least number of occupied bins of a best histogram. -/
def least (f : ℝ → ℝ) (D : Set ℝ) (X : Fin n → ℝ) : ℕ := sInf (List.length '' best f D X)

/-- The greatest number of occupied bins of a best histogram. It counts the bins of the partition, not
the different heights: two neighbouring bins of equal height count as two. -/
def greatest (f : ℝ → ℝ) (D : Set ℝ) (X : Fin n → ℝ) : ℕ := sSup (List.length '' best f D X)

/-- The share of the bins with `k` observations. -/
def share (c : List ℕ) (k : ℕ) : ℝ := (c.count k : ℝ) / c.length

/-! ## Densities -/

/-- A probability density on the line. It need not be bounded, or square integrable. -/
structure Density (f : ℝ → ℝ) : Prop where
  meas : Measurable f
  nonneg : ∀ x, 0 ≤ f x
  integrable : Integrable f
  total : ∫ x, f x = 1

/-- The law of one observation. -/
def law (f : ℝ → ℝ) : Measure ℝ := volume.withDensity fun x => ENNReal.ofReal (f x)

/-- The law of `n` independent observations. -/
def samples (f : ℝ → ℝ) (n : ℕ) : Measure (Fin n → ℝ) := Measure.pi fun _ => law f

/-- A closed interval, bounded or not, that contains the support of `f`. -/
structure IsDomain (f : ℝ → ℝ) (D : Set ℝ) : Prop where
  closed : IsClosed D
  interval : D.OrdConnected
  support : ∀ x, x ∉ D → f x = 0

/-- The places where something can happen: the two ends of the line, and both sides of each point.
`t` is the distance to the point, or to 0 at the ends of the line. -/
def IsEnd (l : Filter ℝ) (t : ℝ → ℝ) : Prop :=
  ((l = atTop ∨ l = atBot) ∧ t = fun x => |x|) ∨
    ∃ z, (l = 𝓝[>] z ∨ l = 𝓝[<] z) ∧ t = fun x => |x - z|

/-- `t |f'| / f`, the order of decay or growth of `f` as a power of `t`. -/
def order (f t : ℝ → ℝ) (x : ℝ) : ℝ := t x * |deriv f x| / f x

/-- On the open interval (a,b) the function `f` is positive with two continuous derivatives, `f'`
has no zero, and `f` is convex or concave. -/
structure Curved (f : ℝ → ℝ) (a b : ℝ) : Prop where
  pos : ∀ x ∈ Ioo a b, 0 < f x
  smooth : ContDiffOn ℝ 2 f (Ioo a b)
  slope : ∀ x ∈ Ioo a b, deriv f x ≠ 0
  convex : ConvexOn ℝ (Ioo a b) f ∨ ConcaveOn ℝ (Ioo a b) f

/-- **The class.** A density with finitely many pieces. On each piece it is zero, or a positive
constant, or curved. At both sides of every point and at both ends of the line its order has a
limit, which may be infinite. Every density that is definable in an o-minimal expansion of the real
field is in this class. Jumps, zeros, poles, flat pieces and all tails are allowed. -/
structure Shape (f : ℝ → ℝ) : Prop where
  density : Density f
  pieces : ∃ Z : Finset ℝ, ∀ a b, a < b → (∀ z ∈ Z, z ∉ Ioo a b) →
    (∀ x ∈ Ioo a b, f x = 0) ∨ (∃ c, 0 < c ∧ ∀ x ∈ Ioo a b, f x = c) ∨ Curved f a b
  order_lim : ∀ l t, IsEnd l t → ∃ L : EReal, Tendsto (fun x => (order f t x : EReal)) l (𝓝 L)

/-- The same one logarithm further out. This decides how heavy the heaviest tails and poles are. A
definable density has this property if the exponential function is definable. -/
def LogShape (f : ℝ → ℝ) : Prop := ∀ l t, IsEnd l t → ∃ L : EReal,
  Tendsto (fun x => (((order f t x - 1) * |Real.log (t x)| : ℝ) : EReal)) l (𝓝 L)

/-- The probability that `f'(X) ≠ 0`. -/
def slopeMass (f : ℝ → ℝ) : ℝ := (law f).real {x | deriv f x ≠ 0}

/-- An open interval on which `f` is a positive constant up to finitely many points. -/
structure IsFlat (f : ℝ → ℝ) (J : Set ℝ) : Prop where
  isOpen : IsOpen J
  nonempty : J.Nonempty
  interval : J.OrdConnected
  const : ∃ c, 0 < c ∧ {x ∈ J | f x ≠ c}.Finite

/-- `J 0, J 1, …` are all maximal flat intervals: each flat interval lies in exactly one of them. -/
structure Flats (f : ℝ → ℝ) {K : ℕ} (J : Fin K → Set ℝ) : Prop where
  flat : ∀ k, IsFlat f (J k)
  all : ∀ S, IsFlat f S → ∃! k, S ⊆ J k

/-! ## How heavy tails and poles are -/

/-- The points near which `f` is unbounded. -/
def poles (f : ℝ → ℝ) : Set ℝ := {z | ¬ ∃ C, ∀ᶠ x in 𝓝 z, f x ≤ C}

/-- `log⁺ |x| + ∑ log⁺ (1/|x - z|)`, summed over the poles `z`. -/
def ell (f : ℝ → ℝ) (x : ℝ) : ℝ := Real.posLog x + ∑ᶠ z ∈ poles f, Real.posLog (x - z)⁻¹

/-- The number that decides the law of the contents: one plus the greatest order of a finite moment
of `ell f`. -/
def index (f : ℝ → ℝ) : ℝ≥0∞ :=
  1 + ⨆ (q : NNReal) (_ : ∫⁻ x, ENNReal.ofReal (ell f x ^ (q : ℝ) * f x) ≠ ∞), (q : ℝ≥0∞)

/-- `(f |f'|)^(1/3)`. Its integral gives the number of bins. -/
def rate (f : ℝ → ℝ) (x : ℝ) : ℝ := (f x * |deriv f x|) ^ (1 / 3 : ℝ)

/-- What the proof of the gap theorem needs at an end: `√|f'|` is integrable there, or `f` is
analytic near the end and `ψ = t f` is regular. Definable densities have this property in every
o-minimal structure whose functions are analytic off finitely many points. -/
def GapEnds (f : ℝ → ℝ) : Prop := ∀ l t, IsEnd l t →
  IntegrableAtFilter (fun x => √|deriv f x|) l ∨
    ((∀ᶠ x in l, AnalyticAt ℝ f x) ∧
      ((∀ᶠ x in l, 0 ≤ deriv (deriv fun y => t y * f y) x) ∨
        ∀ᶠ x in l, deriv (deriv fun y => t y * f y) x ≤ 0) ∧
      Tendsto (fun x => t x ^ 2 * deriv (deriv fun y => t y * f y) x / (t x * f x)) l (𝓝 0))

end TameBins
