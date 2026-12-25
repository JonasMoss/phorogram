module

public import TameBins.CountInterface
public import TameBins.ExhaustMain
public import TameBins.GreedyWindow

/-!
# The sparse law: the parts of the proof as statements

The proof is `oracle/notes/sparse-lean.md`. Far out places are measured by `n` times the mass from
the start of the region. There the best histograms follow the greedy rule of `GreedyPoints`.
-/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace TameBins.Sparse
open OracleCount (Bins sampleMass)
open TameBins.Exhaust (seg)

variable {n : ℕ}

/-- `n` times the mass between `r₀` and `x`, negative to the left of `r₀`. -/
def place (f : ℝ → ℝ) (n : ℕ) (r₀ x : ℝ) : ℝ := n * ∫ t in r₀..x, f t

/-- A far region `(r₀, r₁)` to the right of `z`, with the mass `Y / n`: there `n t f(t) ≤ δ` for the
distance `t` to `z`. Either `r₁ = ∞`, or `z = r₀` is a pole. -/
structure Frame (f : ℝ → ℝ) (D : Set ℝ) (n : ℕ) (δ z r₀ : ℝ) (r₁ : EReal) (Y : ℝ) : Prop where
  density : Density f
  domain : IsDomain f D
  one_le : 1 ≤ n
  left : z ≤ r₀
  lt : (r₀ : EReal) < r₁
  pos : ∀ x ∈ seg r₀ r₁, 0 < f x
  cont : ContinuousOn f (seg r₀ r₁)
  small : ∀ x ∈ seg r₀ r₁, n * ((x - z) * f x) ≤ δ
  total : Y = n * ∫ x in seg r₀ r₁, f x

/-- The places of the observations in the region. -/
def marks (f : ℝ → ℝ) (r₀ : ℝ) (r₁ : EReal) (X : Fin n → ℝ) : Set ℝ :=
  place f n r₀ '' (range X ∩ seg r₀ r₁)

/-- The number of bins with `k` observations whose last observation is in the region. -/
def lastIn (r₀ : ℝ) (r₁ : EReal) (X : Fin n → ℝ) (P : Bins) (k : ℕ) : ℕ :=
  {e ∈ (P : Set (ℝ × ℝ)) | n * sampleMass X e.1 e.2 = k ∧
    ∃ i, X i ∈ Ico e.1 e.2 ∧ X i ∈ seg r₀ r₁ ∧ ∀ j, X j ∈ Ico e.1 e.2 → X j ≤ X i}.ncard

/-! ### The deterministic part -/

/-- `1 / (e^(u/δ) - 1)`. -/
def decay (δ u : ℝ) : ℝ := (Real.exp (u / δ) - 1)⁻¹

/-- The constants of section 1 of the note. -/
structure Constants (ε : ℝ) (B M T K : ℕ) (μ₀ ν μ δ : ℝ) : Prop where
  eps : 0 < ε ∧ ε ≤ 1 / 50
  guard : 1 ≤ B ∧ 36 * (2 / 3 : ℝ) ^ (B / 2 : ℝ) ≤ ε ^ 4 / 24
  sites : M = ⌈Real.exp (B + 3) * (3 / 2 : ℝ) ^ (B / 2 : ℝ)⌉₊
  block : 4 * ((B + 3) * M) ≤ T ∧ 2 * Real.exp (-(T / 4 : ℝ)) ≤ ε ^ 4 / 24
  right : 9 * (2 : ℝ)⁻¹ ^ K ≤ ε ^ 4 / 24
  apart : 0 < μ₀ ∧ μ₀ ≤ 1 / 4 ∧ 27 * T ^ 2 * μ₀ ≤ ε ^ 4 / 24
  nu : ν = μ₀ / (2 * (K + 4 * T) + 6)
  mu : μ = ν / (T + 1)
  delta : 0 < δ ∧ δ ≤ 1 / 2
  late : ∀ u, ν ≤ u → (K + 4 * T + 2 * u) ^ 2 * decay δ u ^ 2 +
    2 * decay δ u * (3 * u + (K + 4 * T) + 1) ≤ μ / 2
  early : ∀ u, ν ≤ u → (K + 4 * T + 2 * u) ^ 2 * decay δ u + 2 * u ^ 2 * decay δ u ≤ ν

/-- The number of points in a set. -/
def num (Ξ I : Set ℝ) : ℕ := (Ξ ∩ I).ncard

/-- A good block (G1 to G4). -/
structure Good (Ξ : Set ℝ) (B M T K : ℕ) (μ₀ : ℝ) (j : ℕ) : Prop where
  gap : ∃ i < M, num Ξ (Ioo (j * T + i * (B + 3)) (j * T + i * (B + 3) + (B + 3))) = 0 ∧
    ∀ a : ℝ, 0 ≤ a → a ≤ j * T + i * (B + 3) →
      (num Ξ (Icc a (j * T + i * (B + 3))) : ℝ) ≤ 3 / 2 * (j * T + i * (B + 3) - a) + B
  some₁ : 1 ≤ num Ξ (Ico (j * T + T / 4) (j * T + T / 2))
  some₂ : 1 ≤ num Ξ (Ico (j * T + T / 2) (j * T + 3 * T / 4))
  few : ∀ u : ℝ, 0 ≤ u → (num Ξ (Icc (j * T) (j * T + u)) : ℝ) ≤ K + 2 * u
  apart : ∀ ξ ∈ Ξ ∩ Icc (j * T : ℝ) (j * T + 2 * T), ∀ η ∈ Ξ ∩ Icc (j * T : ℝ) (j * T + 2 * T),
    ξ ≠ η → ∀ k : ℤ, μ₀ < |ξ - η - k / 2|

/-- Blocks that are not close to the ends of `(0, Y)`. -/
def Inner (ε Y : ℝ) (T j : ℕ) : Prop := ε * Y ≤ j * T ∧ (j + 3) * T ≤ (1 - ε) * Y

/-- The block `j + 1` and its two neighbours are good, and it is not close to the ends. -/
def Calm (Ξ : Set ℝ) (ε Y : ℝ) (B M T K : ℕ) (μ₀ : ℝ) (j : ℕ) : Prop :=
  Inner ε Y T j ∧ Inner ε Y T (j + 1) ∧ Good Ξ B M T K μ₀ j ∧ Good Ξ B M T K μ₀ (j + 1) ∧
    Good Ξ B M T K μ₀ (j + 2)

/-- `Y` is large compared with the error `E` of all counts and with `log n`. -/
structure Large (n : ℕ) (ε δ μ ν E Y : ℝ) : Prop where
  error : 0 < E ∧ E ≤ ε * Y / 6
  deep : 2 * n ^ 2 * decay δ (ε * Y / 2) ≤ (ε * Y / 2) ^ 2 / 16
  late : (n * decay δ (ε * Y)) ^ 2 + 2 * decay δ (ε * Y) * (2 * n + 1) ≤ μ / 2
  early : 3 * n ^ 2 * decay δ (ε * Y) ≤ ν
  double : 2 ≤ Real.exp (ε * Y / δ)

/-- **Theorem D.** Fits close enough to the least loss and the greedy rule give the same bins, up to
bins that end outside of the calm blocks. -/
def DetGoal : Prop := ∀ f D (n : ℕ) (δ z r₀ : ℝ) r₁ Y, Frame f D n δ z r₀ r₁ Y →
  ∀ ε B M T K μ₀ ν μ, Constants ε B M T K μ₀ ν μ δ → ∀ E, Large n ε δ μ ν E Y →
  ∀ X : Fin n → ℝ, Function.Injective X →
  (∀ a b, a < b → |n * sampleMass X a b - (place f n r₀ b - place f n r₀ a)| ≤ E) →
  ∃ τ : ℝ, 0 < τ ∧ ∀ P, NearD D f X τ P →
    ∀ l, Greedy.Upto (marks f r₀ r₁ X) ((1 - ε) * Y) l →
      ∑' k, |(lastIn r₀ r₁ X P (k + 1) : ℝ) - Greedy.sizeCount l (k + 1)| ≤
        2 * num (marks f r₀ r₁ X) {ξ | ¬∃ j, Calm (marks f r₀ r₁ X) ε Y B M T K μ₀ j ∧
          ξ ∈ Ico ((j + 1) * T : ℝ) ((j + 2) * T)}

/-! ### One region, the ends, and the assembly -/

/-- **One far region.** The bins with their last observation in the region follow the sparse law.
The bound `δ` depends on `ε` only. -/
def FrameGoal : Prop := ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧
  ∀ f D z (r₀ : ℕ → ℝ) (r₁ : ℕ → EReal) (Y : ℕ → ℝ),
    (∀ᶠ n in atTop, Frame f D n δ z (r₀ n) (r₁ n) (Y n)) →
    Tendsto (fun n => Y n / n) atTop (𝓝 0) → (∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (9 / 10 : ℝ) ≤ Y n) →
    ∀ᶠ n in atTop, (samples f n).real {X | ¬∃ τ : ℝ, 0 < τ ∧ ∀ P, NearD D f X τ P →
      ∑' k, |(lastIn (r₀ n) (r₁ n) X P (k + 1) : ℝ) -
        √(Real.exp 1) / 2 * sparse (k + 1) * Y n| ≤ ε * Y n} ≤ ε

/-- The region seen in the original coordinates, `s = 1` or `s = -1`. -/
def side (s r₀ : ℝ) (r₁ : EReal) : Set ℝ := {x | s * x ∈ seg r₀ r₁}

/-- **The ends.** If the index is 1, finitely many far regions carry the observations that are far
out, and all other places hold few bins. Ends to the left are reflected, `s = -1`. -/
def EndsGoal : Prop := ∀ f D, Shape f → LogShape f → IsDomain f D → index f = 1 →
  ∃ (N : ℕ) (s z : Fin N → ℝ), 0 < N ∧ (∀ i, s i = 1 ∨ s i = -1) ∧
    ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 2 →
      ∃ (r₀ : Fin N → ℕ → ℝ) (r₁ : Fin N → ℕ → EReal) (Y : Fin N → ℕ → ℝ) (κ : ℕ → ℝ),
        (∀ i, ∀ᶠ n in atTop, Frame (fun x => f (s i * x)) {x | s i * x ∈ D} n δ (z i) (r₀ i n)
          (r₁ i n) (Y i n)) ∧
        (∀ᶠ n in atTop, Pairwise fun i j =>
          Disjoint (side (s i) (r₀ i n) (r₁ i n)) (side (s j) (r₀ j n) (r₁ j n))) ∧
        (∀ i, Tendsto (fun n => Y i n / n) atTop (𝓝 0)) ∧
        (∀ i, ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (9 / 10 : ℝ) ≤ Y i n) ∧
        Tendsto (fun n => n * farMass f n / ∑ i, Y i n) atTop (𝓝 1) ∧
        (∀ᶠ n in atTop, MeetD D f n (⋃ i, side (s i) (r₀ i n) (r₁ i n))ᶜ (κ n)) ∧
        Tendsto (fun n => κ n / ∑ i, Y i n) atTop (𝓝 0)

/-- **Probability.** -/
def ProbGoal : Prop := DetGoal → FrameGoal

/-- **Assembly.** -/
def SparseStep : Prop := FrameGoal → EndsGoal → SparseLaw

end TameBins.Sparse
