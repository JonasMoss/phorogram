module

public import FreeCuts.Balance

/-!
# Uniqueness of the best histogram: definitions and the statements of the parts

See `oracle/notes/gap-smooth.md`. The parts are stated here as propositions, so that they can be proved
independently of each other.
-/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace Rigid
open FreeCuts

variable {n : ℕ} {f f' f'' : ℝ → ℝ}

/-- `H² - 2 H m + 2 H f(x)` for the bin between `p` and `q`, with height `H` and mean `m` of `f`. -/
def edge (f : ℝ → ℝ) (n : ℕ) (p q : Knot) (x : ℝ) : ℝ :=
  height n p q ^ 2 - 2 * height n p q * mean f p q + 2 * height n p q * f x

/-- The derivative of the loss in the place of the knot `z` between `p` and `q`, if the numbers of
observations in the two bins stay the same. -/
def force (f : ℝ → ℝ) (n : ℕ) (p z q : Knot) : ℝ := edge f n z q z.1 - edge f n p z z.1

/-- Knots from `p` to `q`, all of them in the set `A` of allowed knots. -/
structure IsSeg (A : Set Knot) (p q : Knot) (s : List Knot) : Prop where
  chain : s.IsChain fun p q => p.1 < q.1 ∧ p.2 ≤ q.2
  first : s.head? = some p
  last : s.getLast? = some q
  mem : ∀ z ∈ s, z ∈ A

/-- The least loss among all such lists. -/
def IsBest (f : ℝ → ℝ) (n : ℕ) (A : Set Knot) (p q : Knot) (s : List Knot) : Prop :=
  IsSeg A p q s ∧ ∀ s', IsSeg A p q s' → loss f n s ≤ loss f n s'

/-- No force at any inner knot. -/
def Stationary (f : ℝ → ℝ) (n : ℕ) (s : List Knot) : Prop :=
  ∀ u p z q v, s = u ++ p :: z :: q :: v → force f n p z q = 0

/-- All bins have at least the height `h`. -/
def HighBins (n : ℕ) (h : ℝ) (s : List Knot) : Prop :=
  ∀ u p q v, s = u ++ p :: q :: v → h ≤ height n p q

/-- The knots that the sample allows. -/
def allowed (X : Fin n → ℝ) : Set Knot := {z | below X z.1 ≤ z.2 ∧ z.2 ≤ upto X z.1}

/-! ## The parts -/

/-- **Part A.** Almost surely each knot with a force is shared by all best histograms, with its
number of observations. -/
def CommonKnots : Prop := ∀ (f : ℝ → ℝ), IsDensity f → ContinuousOn f (Icc 0 1) → ∀ n : ℕ,
  ∀ᵐ X ∂sampleLaw f n, ∀ s s', IsOptimal f X s → IsOptimal f X s' →
    ∀ u p z q v, s = u ++ p :: z :: q :: v → force f n p z q ≠ 0 → z ∈ s'

/-- **Part B.** Two best lists between the same ends agree if all inner knots are without force, `f`
is strictly monotone, and `f` and `f'` vary little in comparison to the size of `f`. No probability.
The point `e` is one of the two ends. -/
def Rigidity : Prop := ∃ c : ℝ, 0 < c ∧ ∀ (f f' f'' : ℝ → ℝ) (n : ℕ) (A : Set Knot) (p q : Knot)
  (s s' : List Knot) (m e : ℝ), 0 < n → p.1 < q.1 → 0 < m → (e = p.1 ∨ e = q.1) →
  (∀ x ∈ Icc p.1 q.1, HasDerivWithinAt f (f' x) (Icc p.1 q.1) x) →
  (∀ x ∈ Icc p.1 q.1, HasDerivWithinAt f' (f'' x) (Icc p.1 q.1) x) →
  ContinuousOn f'' (Icc p.1 q.1) →
  (StrictMonoOn f (Icc p.1 q.1) ∨ StrictAntiOn f (Icc p.1 q.1)) →
  (∀ x ∈ Icc p.1 q.1, m ≤ f x) →
  ∫ x in p.1..q.1, (|f' x| + abs (∫ t in e..x, |f'' t|)) ≤ c * m →
  (∀ y ∈ A, ∀ z ∈ A, y.1 < z.1 → y.2 ≤ z.2) →
  IsBest f n A p q s → IsBest f n A p q s' → Stationary f n s → Stationary f n s' →
  HighBins n (m / 2) s → HighBins n (m / 2) s' → s = s'

/-- `f` is twice continuously differentiable on [0,1], with derivatives `f'` and `f''`. -/
structure Smooth2 (f f' f'' : ℝ → ℝ) : Prop where
  density : IsDensity f
  pos : ∀ x ∈ Icc (0 : ℝ) 1, 0 < f x
  one : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt f (f' x) (Icc 0 1) x
  two : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt f' (f'' x) (Icc 0 1) x
  cont : ContinuousOn f'' (Icc 0 1)

/-- The list `K` runs from `(0,0)` to `(1,n)`, its steps have lengths between `a` and `b`, and all
best histograms of the sample have all knots of `K`. -/
structure Shared (f : ℝ → ℝ) (X : Fin n → ℝ) (a b : ℝ) (K : List Knot) : Prop where
  first : K.head? = some (0, 0)
  last : K.getLast? = some (1, n)
  step : K.IsChain fun p q => p.1 + a ≤ q.1 ∧ q.1 ≤ p.1 + b
  mem : ∀ s, IsOptimal f X s → ∀ z ∈ K, z ∈ s

/-- `f` is strictly monotone on [0,1]. Its derivative may have zeros. -/
def Monotonic (f : ℝ → ℝ) : Prop := StrictMonoOn f (Icc 0 1) ∨ StrictAntiOn f (Icc 0 1)

/-- **Part C.** If `f` is strictly monotone, then with high probability there are shared knots whose
distances lie between two constants, the larger one as small as we like. The bound of the
probability is for the outer measure. -/
def SharedKnots : Prop := ∀ (f f' f'' : ℝ → ℝ), Smooth2 f f' f'' → Monotonic f →
  ∀ δ : ℝ, 0 < δ → ∃ a C c : ℝ, 0 < a ∧ 0 < c ∧ ∀ n : ℕ,
    (sampleLaw f n).real {X | ¬ ∃ K, Shared f X a δ K} ≤ C * Real.exp (-(c * (n : ℝ) ^ (1/6 : ℝ)))

/-- **Part D.** Two shared knots at a small distance, with enough observations between them. If `f`
is strictly monotone there, all best histograms agree between them. -/
def Agreement : Prop := ∀ (f f' f'' : ℝ → ℝ), Smooth2 f f' f'' → ∃ δ : ℝ, 0 < δ ∧ ∀ n : ℕ, 0 < n →
  ∀ᵐ X ∂sampleLaw f n, ∀ p q : Knot, p.1 < q.1 → q.1 ≤ p.1 + δ →
    (StrictMonoOn f (Icc p.1 q.1) ∨ StrictAntiOn f (Icc p.1 q.1)) →
    3 / 4 * (n * ∫ x in p.1..q.1, f x) ≤ (q.2 : ℝ) - p.2 →
    (∀ s, IsOptimal f X s → p ∈ s ∧ q ∈ s) →
    ∀ s s', IsOptimal f X s → IsOptimal f X s' →
      ∀ z : Knot, p.1 ≤ z.1 → z.1 ≤ q.1 → (z ∈ s ↔ z ∈ s')

/-! ## The first goal -/

/-- **Uniqueness.** If `f > 0` is twice continuously differentiable and strictly monotone on [0,1],
the best histogram is unique with a probability of at least `1 - C exp(-c n^(1/6))`. -/
def UniqueBest : Prop := ∀ (f f' f'' : ℝ → ℝ), Smooth2 f f' f'' → Monotonic f →
  ∃ C c : ℝ, 0 < c ∧ ∀ n : ℕ,
    (sampleLaw f n).real {X | ¬ ∃! s, IsOptimal f X s} ≤ C * Real.exp (-(c * (n : ℝ) ^ (1/6 : ℝ)))

end Rigid
