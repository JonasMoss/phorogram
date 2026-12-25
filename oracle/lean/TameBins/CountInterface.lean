module

public import TameBins.Goals
public import TameBins.LinksBins
public import LineCount.Window

/-!
# The count law for finite `∫ (f |f'|)^(1/3)`: the parts of the proof as statements

Bins are half-open intervals [l,r), as in `LineCount`, and `f` need not be square integrable. So the
loss is `∫ H² - 2 ∫ H f`, the sum of `binValue`.
-/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace TameBins
open OracleCount (Bins LineFit binValue meets occupied sizeCount insideBins borelMass)
open OracleCount.SharpCount (countC)

variable {n : ℕ}

/-- Fits with all knots in `D`. -/
def FitD (D : Set ℝ) (X : Fin n → ℝ) (B : Bins) : Prop :=
  LineFit X B ∧ ∀ e ∈ B, e.1 ∈ D ∧ e.2 ∈ D

/-- The loss `∫ H² - 2 ∫ H f` is within `τ` of the least one. -/
def NearD (D : Set ℝ) (f : ℝ → ℝ) (X : Fin n → ℝ) (τ : ℝ) (B : Bins) : Prop :=
  FitD D X B ∧ ∀ C, FitD D X C →
    ∑ e ∈ B, binValue f X e.1 e.2 ≤ ∑ e ∈ C, binValue f X e.1 e.2 + τ

/-- With a probability that tends to one, all fits close enough to the least loss have the
property. -/
def Mostly (f : ℝ → ℝ) (D : Set ℝ) (A : ∀ n : ℕ, (Fin n → ℝ) → Bins → Prop) : Prop :=
  Tendsto (fun n : ℕ => samples f n
    {X | ¬∃ τ : ℝ, 0 < τ ∧ ∀ B, NearD D f X τ B → A n X B}) atTop (𝓝 0)

/-- The number of bins with an observation in `S` is bounded in mean by `c`, for all fits close
enough to the least loss. -/
def MeetD (D : Set ℝ) (f : ℝ → ℝ) (n : ℕ) (S : Set ℝ) (c : ℝ) : Prop :=
  ∃ U : (Fin n → ℝ) → ℝ, Integrable U (samples f n) ∧ (∫ X, U X ∂samples f n) ≤ c ∧
    ∀ᵐ X ∂samples f n, ∃ τ : ℝ, 0 < τ ∧ ∀ B, NearD D f X τ B → (meets X B S : ℝ) ≤ U X

/-- The number and the contents of the bins inside the window [u,u+w] are close to the limits. -/
def InsideLaw (f : ℝ → ℝ) (u w ε : ℝ) (K : ℕ) (X : Fin n → ℝ) (B : Bins) : Prop :=
  |(occupied X (insideBins B u (u + w)) : ℝ) -
      countC * (∫ x in u..u + w, rate f x) * (n : ℝ) ^ (2 / 3 : ℝ)| ≤ ε * (n : ℝ) ^ (2 / 3 : ℝ) ∧
    ∀ k < K, |(sizeCount X (insideBins B u (u + w)) (k + 1) : ℝ) -
      borelMass (k + 1) * (countC * (∫ x in u..u + w, rate f x) * (n : ℝ) ^ (2 / 3 : ℝ))| ≤
        ε * (n : ℝ) ^ (2 / 3 : ℝ)

/-- **Part A.** The law of the bins inside a window near which `f` is positive and smooth with
`f' ≠ 0`. -/
def WindowGoal : Prop := ∀ f D, Density f → IsDomain f D → ∀ u w ρ : ℝ, 0 < w → 0 < ρ →
  ContDiffOn ℝ 1 f (Ioo (u - ρ) (u + w + ρ)) →
  (∀ x ∈ Ioo (u - ρ) (u + w + ρ), 0 < f x ∧ deriv f x ≠ 0) →
  ∀ ε : ℝ, 0 < ε → ∀ K : ℕ, Mostly f D fun _ X B => InsideLaw f u w ε K X B

/-- An open interval, perhaps empty, on which `f` is positive, smooth and monotone. -/
structure MonoPiece (f : ℝ → ℝ) (a b : ℝ) : Prop where
  pos : ∀ x ∈ Ioo a b, 0 < f x
  smooth : ContDiffOn ℝ 1 f (Ioo a b)
  mono : MonotoneOn f (Ioo a b) ∨ AntitoneOn f (Ioo a b)

/-- **Part B.** Few bins in a short interval: at most `C (n (b-a) sup f)^(2/3)` in mean. -/
def FewGoal : Prop := ∃ C : ℝ, 0 < C ∧ ∀ f D, Density f → IsDomain f D → ∀ a b M : ℝ, a ≤ b →
  MonoPiece f a b → (∀ x ∈ Ioo a b, f x ≤ M) → ∀ n : ℕ,
    MeetD D f n (Ioo a b) (C * (n * ((b - a) * M)) ^ (2 / 3 : ℝ))

/-- **Part C.** On an interval where `f` is constant the number of bins is `o(n^(2/3))`. -/
def FlatGoal : Prop := ∀ f D, Density f → IsDomain f D → ∀ a b c : ℝ, a < b → 0 < c →
  (∀ x ∈ Ioo a b, f x = c) → ∀ ε : ℝ, 0 < ε →
    Mostly f D fun n X B => (meets X B (Ioo a b) : ℝ) ≤ ε * (n : ℝ) ^ (2 / 3 : ℝ)

/-- A finite set of disjoint windows, finitely many flat intervals, and a sequence of monotone pieces
with a small sum. Together they cover almost all of the density. -/
structure Exhaustion (f : ℝ → ℝ) (η : ℝ) (W F : Finset (ℝ × ℝ)) (S : ℕ → ℝ × ℝ) (M : ℕ → ℝ) :
    Prop where
  window : ∀ p ∈ W, 0 < p.2 ∧ ∃ ρ : ℝ, 0 < ρ ∧
    ContDiffOn ℝ 1 f (Ioo (p.1 - ρ) (p.1 + p.2 + ρ)) ∧
      ∀ x ∈ Ioo (p.1 - ρ) (p.1 + p.2 + ρ), 0 < f x ∧ deriv f x ≠ 0
  disjoint : ∀ p ∈ W, ∀ q ∈ W, p = q ∨ p.1 + p.2 ≤ q.1 ∨ q.1 + q.2 ≤ p.1
  flat : ∀ p ∈ F, p.1 < p.2 ∧ ∃ c : ℝ, 0 < c ∧ ∀ x ∈ Ioo p.1 p.2, f x = c
  piece : ∀ k, (S k).1 ≤ (S k).2 ∧ MonoPiece f (S k).1 (S k).2 ∧
    ∀ x ∈ Ioo (S k).1 (S k).2, f x ≤ M k
  bound : ∀ k, 0 ≤ M k
  summable : Summable fun k => (((S k).2 - (S k).1) * M k) ^ (2 / 3 : ℝ)
  small : ∑' k, (((S k).2 - (S k).1) * M k) ^ (2 / 3 : ℝ) ≤ η
  cover : ∀ᵐ x, f x ≠ 0 → (∃ p ∈ W, x ∈ Ico p.1 (p.1 + p.2)) ∨ (∃ p ∈ F, x ∈ Ioo p.1 p.2) ∨
    ∃ k, x ∈ Ioo (S k).1 (S k).2
  rate : ∫ x, TameBins.rate f x ≤ (∑ p ∈ W, ∫ x in p.1..p.1 + p.2, TameBins.rate f x) + η

/-- **Part D.** If the integral of the rate is finite, windows and flat intervals exhaust `f`. -/
def ExhaustGoal : Prop := ∀ f, Shape f → Integrable (rate f) → ∀ η : ℝ, 0 < η →
  ∃ W F S M, Exhaustion f η W F S M

/-- **Assembly.** -/
def AssemblyGoal : Prop := WindowGoal → FewGoal → FlatGoal → ExhaustGoal → CountLaw

end TameBins
