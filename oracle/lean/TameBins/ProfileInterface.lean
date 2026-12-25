module

public import TameBins.ChainInterface
public import TameBins.SparseInterface

/-!
# The contents law: the finite problem and the knots after isolated points, as statements

Sections 1 and 2 of `oracle/notes/contents-proof.md`. Places are measured by `n` times the mass from
the start of a far region.
-/

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace TameBins.Profile
open OracleCount (Bins sampleMass)
open TameBins.Exhaust (seg)
open TameBins.Sparse (place marks decay num Frame)

/-! ### The finite problem -/

/-- Bins `(c, l, r)` from left to right with `c ≥ 1` points each. The points are `x 1 < x 2 < ...`.
`K` of them are used before the place `t`, and all points up to number `N` are used before `s`. A
point at an end of a bin may be counted on either side. There may be gaps between the bins. -/
def Pack (x : ℕ → ℝ) (N : ℕ) (s : ℝ) : ℕ → ℝ → List (ℕ × ℝ × ℝ) → Prop
  | K, t, [] => K = N ∧ t ≤ s
  | K, t, (c, l, r) :: P => 1 ≤ c ∧ K + c ≤ N ∧ t ≤ l ∧ l < r ∧ l ≤ x (K + 1) ∧ x (K + c) ≤ r ∧
      (K + c < N → r ≤ x (K + c + 1)) ∧ Pack x N s (K + c) r P

/-- The list of the counts. -/
def counts (P : List (ℕ × ℝ × ℝ)) : List ℕ := P.map Prod.fst

/-- The cost of the bins if the place `y` has the coordinate `S y`. -/
def packCost (S : ℝ → ℝ) (P : List (ℕ × ℝ × ℝ)) : ℝ :=
  (P.map fun e => (e.1 : ℝ) * (e.1 - 2 * (e.2.2 - e.2.1)) / (S e.2.2 - S e.2.1)).sum

/-- The standard case: the bins fill `[x 0, x N]`, the first point is not counted, the last one is. -/
def Pack₀ (x : ℕ → ℝ) (N : ℕ) (P : List (ℕ × ℝ × ℝ)) : Prop := Pack x N (x N) 0 (x 0) P

/-- `cs` is the only best list of counts: all other lists cost more, by a fixed amount. -/
def OnlyBest (S : ℝ → ℝ) (x : ℕ → ℝ) (N : ℕ) (cs : List ℕ) : Prop :=
  ∃ P g, 0 < g ∧ Pack₀ x N P ∧ counts P = cs ∧
    ∀ Q, Pack₀ x N Q → counts Q ≠ cs → packCost S P + g ≤ packCost S Q

/-- The points of `Ξ` from `σ` to `σ'` are `x 0 < ... < x N`. -/
structure Points (Ξ : Set ℝ) (σ σ' : ℝ) (N : ℕ) (x : ℕ → ℝ) : Prop where
  strict : StrictMonoOn x (Iic N)
  image : x '' Iic N = Ξ ∩ Icc σ σ'
  first : x 0 = σ
  last : x N = σ'

/-- `cs` is the only best list between the points `σ` and `σ'` of `Ξ`. -/
def Between (S : ℝ → ℝ) (Ξ : Set ℝ) (σ σ' : ℝ) (cs : List ℕ) : Prop :=
  ∃ N x, 1 ≤ N ∧ Points Ξ σ σ' N x ∧ OnlyBest S x N cs

/-- The model: constant intensity `lam / x`. -/
def model (lam y : ℝ) : ℝ := Real.exp (y / lam)

/-- The increments of `S` and `S'` on `I` agree up to a constant factor and factors `e^(±κ)`. -/
def Close (κ : ℝ) (I : Set ℝ) (S S' : ℝ → ℝ) : Prop := ∃ A : ℝ, 0 < A ∧ ∀ s ∈ I, ∀ t ∈ I, s < t →
  Real.exp (-κ) * (A * (S t - S s)) ≤ S' t - S' s ∧ S' t - S' s ≤ Real.exp κ * (A * (S t - S s))

/-- The points `x 0, ..., x N` as a sequence. -/
def pad {N : ℕ} (x : Fin (N + 1) → ℝ) (k : ℕ) : ℝ := if h : k < N + 1 then x ⟨k, h⟩ else 0

/-- **No ties** (Proposition 3). -/
def NoTieGoal : Prop := ∀ lam : ℝ, 0 < lam → ∀ N : ℕ, 1 ≤ N → ∀ᵐ x : Fin (N + 1) → ℝ,
  StrictMono x → ∃ cs, OnlyBest (model lam) (pad x) N cs

/-- **Local stability** (Lemmas 1 and 4). The only best list stays the only best list if the points
move a little and `S` is close to the model. -/
def LocalGoal : Prop := ∀ lam : ℝ, 0 < lam → ∀ (N : ℕ) (cs : List ℕ), 1 ≤ N →
  ∀ x : Fin (N + 1) → ℝ, StrictMono x → OnlyBest (model lam) (pad x) N cs →
    ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ x' in 𝓝 x, ∀ S,
      Close κ (Icc (x' 0) (x' (Fin.last N))) (model lam) S → OnlyBest S (pad x') N cs

/-- The set of points with a given best list is measurable. It is open, by local stability. -/
def MeasGoal : Prop := ∀ lam : ℝ, 0 < lam → ∀ (N : ℕ) (cs : List ℕ), 1 ≤ N →
  MeasurableSet {x : Fin (N + 1) → ℝ | StrictMono x ∧ OnlyBest (model lam) (pad x) N cs}

/-- **Stability** (Lemma 5). For each `lam` there is an event with a small probability. The bound `κ`
does not depend on `lam`. -/
def StableGoal : Prop := ∀ ε M L η : ℝ, 0 < ε → ε ≤ M → 0 < L → 0 < η → ∃ κ : ℝ, 0 < κ ∧
  ∀ lam ∈ Icc ε M, Greedy.gapLaw {w | ¬∀ σ ∈ Greedy.points w ∩ Ioc 0 L,
      ∀ σ' ∈ Greedy.points w ∩ Ioc 0 L, σ < σ' →
        ∃ cs, ∀ S, Close κ (Ioc 0 L) (model lam) S → Between S (Greedy.points w) σ σ' cs} ≤
    ENNReal.ofReal η

/-- **Stretches.** The points in the stretches `(i L, (i+1) L]` are independent, and each stretch looks
like the first one. All measures are outer measures. -/
def StretchGoal : Prop := ∀ L : ℝ, 0 < L → ∀ (m : ℕ) (p : (Fin m → Set ℝ) → Prop),
  Greedy.gapLaw {w | p fun i => (· - i * L) '' (Greedy.points w ∩ Ioc (i * L) ((i + 1) * L))} ≤
    Measure.pi (fun _ : Fin m => Greedy.gapLaw) {v | p fun i => Greedy.points (v i) ∩ Ioc 0 L}

/-! ### Knots after isolated points -/

/-- The constants of a block, for the bound `M` on `n t f(t)`. -/
structure Sizes (M B u₀ : ℝ) (G : ℕ) : Prop where
  pos : 0 < M ∧ 1 ≤ B ∧ 0 < u₀
  late : ∀ u, u₀ ≤ u →
    (B + 1 + 2 * u) ^ 2 * decay M u ^ 2 + 2 * decay M u * (3 * u + B + 2) ≤ 1 / 16
  gap : B + 8 + 2 * u₀ + 2 * M ≤ G

/-- A good block at `b`: one point between two gaps, and not too many points on both sides. On the
right the bound is needed up to the distance `h` only. -/
structure Block (Ξ : Set ℝ) (B : ℝ) (G : ℕ) (h b : ℝ) : Prop where
  before : num Ξ (Ico b (b + G)) = 0
  one : num Ξ (Ico (b + G) (b + G + 1)) = 1
  after : num Ξ (Ico (b + G + 1) (b + 2 * G + 1)) = 0
  left : ∀ a, 0 ≤ a → a ≤ b → (num Ξ (Icc a b) : ℝ) ≤ 3 / 2 * (b - a) + B
  right : ∀ u, 0 ≤ u → u ≤ h →
    (num Ξ (Icc (b + 2 * G + 1) (b + 2 * G + 1 + u)) : ℝ) ≤ B + 2 * u

/-- The number of bins with `k` observations whose last observation has its place in `J`. -/
def lastAt {n : ℕ} (f : ℝ → ℝ) (r₀ : ℝ) (r₁ : EReal) (J : Set ℝ) (X : Fin n → ℝ) (P : Bins)
    (k : ℕ) : ℕ :=
  {e ∈ (P : Set (ℝ × ℝ)) | n * sampleMass X e.1 e.2 = k ∧
    ∃ i, X i ∈ Ico e.1 e.2 ∧ X i ∈ seg r₀ r₁ ∧ place f n r₀ (X i) ∈ J ∧
      ∀ j, X j ∈ Ico e.1 e.2 → X j ≤ X i}.ncard

/-- **Between two blocks** (Lemma 6 and Proposition 8). Fits close enough to the least loss have a bin
with the isolated observation of each good block only, and between two such observations they have
the bins of the finite problem. `S` is the inverse of the scale `place f n r₀`. -/
def BlockGoal : Prop := ∀ f D (n : ℕ) (M z r₀ : ℝ) r₁ Y, Frame f D n M z r₀ r₁ Y →
  AntitoneOn f (seg r₀ r₁) → ∀ B u₀ G, Sizes M B u₀ G →
  ∀ h, 0 < h → n ^ 2 * decay M h ^ 2 + 2 * decay M h * (2 * n + 1) ≤ 1 / 16 →
  ∀ E h₁, 0 < E → 3 * E ≤ h₁ → 2 * h₁ ≤ Y → 2 * n ^ 2 * decay M h₁ ≤ h₁ ^ 2 / 16 →
  ∀ X : Fin n → ℝ, Function.Injective X →
  (∀ a b, a < b → |n * sampleMass X a b - (place f n r₀ b - place f n r₀ a)| ≤ E) →
  ∀ S : ℝ → ℝ, (∀ y ∈ Ioo 0 Y, place f n r₀ (S y) = y) →
  ∃ τ : ℝ, 0 < τ ∧ ∀ P, NearD D f X τ P →
    ∀ b, 2 * h₁ ≤ b → b + 2 * G + 1 + h < Y → Block (marks f r₀ r₁ X) B G h b →
    ∀ σ ∈ marks f r₀ r₁ X ∩ Ico (b + G) (b + G + 1), lastAt f r₀ r₁ {σ} X P 1 = 1 ∧
      ∀ b', b + 2 * G + 1 ≤ b' → b' + 2 * G + 1 + h < Y → Block (marks f r₀ r₁ X) B G h b' →
      ∀ σ' ∈ marks f r₀ r₁ X ∩ Ico (b' + G) (b' + G + 1),
      ∀ cs, Between S (marks f r₀ r₁ X) σ σ' cs →
        ∀ k, lastAt f r₀ r₁ (Ioc σ σ') X P k = cs.count k

end TameBins.Profile
