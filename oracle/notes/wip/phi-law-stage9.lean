import PhiFinite.LawMain
import PhiFinite.LossDefs
import PhiFinite.CellsDefs

/-! # Statements for stage 9 of `oracle/notes/phi-law-finite.md`: Proposition 4

Scratch file. All proofs are `sorry`. The final theorem is `local_law : LocalLaw`. The paper proof
is section 9 of the note. The parts use only the statements of each other:

* Part A: one window on one path (`move_even`, `move_fine`, `window_shape`).
* Part B: the level of a kink size is a function of the outside (`lev_*`).
* Part C: the mean over the inside (`under_count`, `level_err`). It uses stage 7 and no chains.
* Part D: ties (`ties_rare`). It uses stage 6 and no windows.
* Part E: the sums over the windows and the constants.

Only positive kinks occur in A to E. The path -g has the same chain and the same law, so the
negative kinks give the same means. The window c has the cells cN, …, cN+N-1. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
noncomputable section
namespace OracleCount.PhiFinite
open SharpRisk MeshExcess
open SharpCount.Mesh (path cellSlope)

/-! ## Definitions. The first three are those of the file for stage 8 -/

def cost (δ e : ℝ) (S : Set ℕ) (M : ℕ) (g : ℕ → ℝ) : ℝ := opt (finCost δ e (wall δ e S M g) g) M

def meanCost (δ e : ℝ) (S : Set ℕ) (M : ℕ) : ℝ := ∫ g, cost δ e S M g ∂gaussLaw

def kink (δ : ℝ) (g : ℕ → ℝ) (i p j : ℕ) : ℝ :=
  (MeshExcess.slope g p j - MeshExcess.slope g i p) / √δ

/-- F_* of the chain Q, without site costs. -/
def chainCost (δ e : ℝ) (g : ℕ → ℝ) (Q : Finset ℕ) : ℝ :=
  open scoped Classical in
  ∑ y ∈ (Q ×ˢ Q).filter fun y => Next Q y.1 y.2, finCost δ e 0 g y.1 y.2

/-- The odd points of the window c. -/
def win (N c : ℕ) : Set ℕ := {k | Odd k ∧ k / N = c}

/-- The steps from the point a on. -/
def stepsFrom (a : ℕ) (g : ℕ → ℝ) (l : ℕ) : ℝ := g (a+l)

/-- The highest point of the window at a, over W(a), in units of √δ. The last step of the window
belongs to the outside, so there are N-1 steps. -/
def high (a N : ℕ) (g : ℕ → ℝ) : ℝ := top 0 (stepsFrom a g) (N-1)

/-- The highest even point. -/
def highEven (a N : ℕ) (g : ℕ → ℝ) : ℝ := topPar 0 0 (stepsFrom a g) (N-1)

/-- What the window loses if only even points are allowed. -/
def gap (a N : ℕ) (g : ℕ → ℝ) : ℝ := loss 0 0 (stepsFrom a g) (N-1)

/-- p is a knot of P in the open window, with bins of length at least ρ, with λ and both slopes at
most Y, and with a positive kink. -/
def Mild (δ ρ Y : ℝ) (P : Finset ℕ) (a N : ℕ) (g : ℕ → ℝ) (i p j : ℕ) : Prop :=
  Next P i p ∧ Next P p j ∧ a < p ∧ p < a + N ∧ ρ ≤ δ * ((p:ℝ) - i) ∧ ρ ≤ δ * ((j:ℝ) - p) ∧
    δ * ((j:ℝ) - i) ≤ Y ∧ |MeshExcess.slope g i p| ≤ Y * √δ ∧ |MeshExcess.slope g p j| ≤ Y * √δ ∧
    0 < kink δ g i p j

/-- No step near the window is large. It fails with a probability of a high order in δ. So no
constant for calm insides is needed. -/
def Quiet (δ Y : ℝ) (a : ℕ) (g : ℕ → ℝ) : Prop :=
  ∀ k : ℕ, δ * |(k:ℝ) - a| ≤ 2*Y + 1 → |g k| ≤ δ^(-(1/16) : ℝ)

/-- Outside of the window the path is nowhere far above the highest point of the window. The first
part excludes windows near 0. -/
def Under (δ K w : ℝ) (a N : ℕ) (g : ℕ → ℝ) : Prop :=
  w ≤ δ * a ∧ ∀ t : ℕ, Even t →
    (t ≤ a → δ * ((a:ℝ) - t) ≤ w →
      psum g t - psum g a ≤ high a N g + K * (1 + √δ * ((a:ℝ) - t))) ∧
    (a + N ≤ t → δ * ((t:ℝ) - (a+N : ℕ)) ≤ w →
      psum g t - psum g a ≤ high a N g + K * (1 + √δ * ((t:ℝ) - (a+N : ℕ))))

/-! ### The level

A chain with one knot in the window has two outer knots i < a and j ≥ a+N. Put its knot at the
place a and at the height x over W(a). Up to small errors its cost is a linear function of x with
the slope -2√δκ. The least of these lines is concave in x, and it does not depend on the inside of
the window. The level of u is the height from which on the least line has a kink above u and is not
worse than all chains without a knot in the window. -/

/-- The cost of the bin (i, j) with the flag of one end only. -/
def halfCost (δ e : ℝ) (g : ℕ → ℝ) (i j : ℕ) (f : ℝ) : ℝ :=
  baseCost (δ * √δ) g i j + e / ((j:ℝ) - i) + √e * (δ * √δ) * ((j:ℝ) - i) * f

/-- The line of the outer knots i, j. The tax of the knot in the window is left out. -/
def lineCost (δ e : ℝ) (S : Set ℕ) (a M : ℕ) (g : ℕ → ℝ) (i j : ℕ) (x : ℝ) : ℝ :=
  let b := wall δ e S M g
  opt (finCost δ e b g) i + halfCost δ e g i a (flagF g i) + halfCost δ e g a j (flagF g j) +
    b j + opt (fun k l => finCost δ e b g (j+k) (j+l)) (M-j) - 2 * √δ * kink δ g i a j * x

/-- The outer knots that are considered. -/
def Menu (δ ρ Y : ℝ) (a N M : ℕ) (g : ℕ → ℝ) (i j : ℕ) : Prop :=
  i < a ∧ a + N ≤ j ∧ j ≤ M ∧ ρ/2 ≤ δ * ((a:ℝ) - i) ∧ δ * ((a:ℝ) - i) ≤ 2*Y ∧
    ρ/2 ≤ δ * ((j:ℝ) - a) ∧ δ * ((j:ℝ) - a) ≤ 2*Y ∧ |MeshExcess.slope g i a| ≤ 2*Y * √δ ∧
    |MeshExcess.slope g a j| ≤ 2*Y * √δ ∧ 0 < kink δ g i a j

/-- The level of u. It is 1/δ, which no quiet path reaches, if there is no such height. The cost of
the chains without a knot in the window is V(S) with all points of the window forbidden. -/
def lev (δ e ρ Y : ℝ) (S : Set ℕ) (a N M : ℕ) (u : ℝ) (g : ℕ → ℝ) : ℝ :=
  sInf ({1/δ} ∪ {x | 0 ≤ x ∧ ∃ i j, Menu δ ρ Y a N M g i j ∧ u < kink δ g i a j ∧
    lineCost δ e S a M g i j x ≤ cost δ e (S ∪ Ioo a (a+N)) M g ∧
    ∀ i' j', Menu δ ρ Y a N M g i' j' → kink δ g i' a j' ≤ u →
      lineCost δ e S a M g i j x ≤ lineCost δ e S a M g i' j' x})

/-- The window is firm at u: also the even points pass the level, by more than h. -/
def Firm (δ e ρ Y h : ℝ) (S : Set ℕ) (a N M : ℕ) (u : ℝ) (g : ℕ → ℝ) : Prop :=
  lev δ e ρ Y S a N M u g + h < highEven a N g

/-! ## Part A. One window, on one path -/

/-- **From above.** The window c is fine. The knot p moves to the highest even point. -/
theorem move_even : ∀ (e ρ Y ε : ℝ) (N : ℕ), 0 < e → e ≤ 1 → 0 < ρ → 0 < Y → 0 < ε → 0 < N →
    Even N → ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ (δ : ℝ) (M c : ℕ) (S : Set ℕ) (g : ℕ → ℝ) (i p j : ℕ), 0 < δ →
      δ ≤ δ₀ → Even M → (c+1)*N ≤ M → (∀ k ∈ S, Odd k) → Quiet δ Y (c*N) g →
      Mild δ ρ Y (chain δ e S M g) (c*N) N g i p j →
        cost δ e (S ∪ win N c) M g ≤ cost δ e S M g +
          √δ * (2 * kink δ g i p j * gap (c*N) N g + √e * (δ * ((j:ℝ) - i)) + ε) := by
  sorry

/-- **From below.** The window c is coarse. The knot p moves to the highest point. -/
theorem move_fine : ∀ (e ρ Y ε : ℝ) (N : ℕ), 0 < e → e ≤ 1 → 0 < ρ → 0 < Y → 0 < ε → 0 < N →
    Even N → ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ (δ : ℝ) (M c : ℕ) (S : Set ℕ) (g : ℕ → ℝ) (i p j : ℕ), 0 < δ →
      δ ≤ δ₀ → Even M → (c+1)*N ≤ M → (∀ k ∈ S, Odd k ∧ k / N ≠ c) → Quiet δ Y (c*N) g →
      Mild δ ρ Y (chain δ e (S ∪ win N c) M g) (c*N) N g i p j →
        cost δ e S M g + √δ * (2 * kink δ g i p j * gap (c*N) N g -
          √e * (δ * ((j:ℝ) - i)) - ε) ≤ cost δ e (S ∪ win N c) M g := by
  sorry

/-- (a) A path that comes close to the level is under a wedge. -/
def LevelUnder (δ e ρ s U Y h K w : ℝ) (S : Set ℕ) (a N M : ℕ) (g : ℕ → ℝ) : Prop :=
  ∀ u ∈ Ioo s U, lev δ e ρ Y S a N M u g < high a N g + h + 2 → Under δ K w a N g

/-- (b) The kink of a mild knot and the level agree, up to the slack h in the height and the factor
1-x. Only the concavity of the least line is used here, and nothing on ties. -/
def LevelKnot (δ e ρ s U Y h x : ℝ) (S : Set ℕ) (a N M : ℕ) (g : ℕ → ℝ) : Prop :=
  ∀ i p j, Mild δ ρ Y (chain δ e S M g) a N g i p j → ∀ u ∈ Ioo s U,
    (u ≤ (1-x) * kink δ g i p j → lev δ e ρ Y S a N M u g ≤ high a N g + h) ∧
    (Firm δ e ρ Y h S a N M u g → (1-x) * u ≤ kink δ g i p j)

/-- (c) In a firm window the chain has a knot. And if λ ≤ Y at its knots there, then a nearly
optimal chain Q has one knot in the window, with a kink that is at least v, up to σ', for all v at
which the window is firm. -/
def FirmChain (δ e ρ s U Y h γ σ' : ℝ) (S : Set ℕ) (a N M : ℕ) (g : ℕ → ℝ) : Prop :=
  (∃ u ∈ Ioo s U, Firm δ e ρ Y h S a N M u g) →
    (∃ p ∈ chain δ e S M g, a < p ∧ p < a + N) ∧
    ((∀ i p j, Next (chain δ e S M g) i p → Next (chain δ e S M g) p j → a < p → p < a + N →
        δ * ((j:ℝ) - i) ≤ Y) →
      ∃ Q : Finset ℕ, Part Q M ∧ (∀ k ∈ Q, k ∉ S) ∧ chainCost δ e g Q ≤ cost δ e S M g + γ ∧
        ∃ i p j, Next Q i p ∧ Next Q p j ∧ a < p ∧ p < a + N ∧ ρ/4 ≤ δ * ((p:ℝ) - i) ∧
          ρ/4 ≤ δ * ((j:ℝ) - p) ∧ ∀ v ∈ Ioo s U, Firm δ e ρ Y h S a N M v g →
            v ≤ kink δ g i p j + σ')

/-- **One window.** s is the smallest and U the largest kink size that is used, x a small relative
error. h is chosen after Y, s, x, and N after h. -/
theorem window_shape : ∀ e ρ s U Y x : ℝ, 0 < e → e ≤ 1 → 0 < ρ → ρ ≤ 1 → 0 < s → s < U → 1 ≤ Y →
    0 < x → x < 1 → ∃ h₀ : ℝ, 1 ≤ h₀ ∧ ∀ h : ℝ, h₀ ≤ h → ∃ K w : ℝ, 0 < K ∧ 0 < w ∧ w ≤ 1 ∧
    ∀ (γ σ' : ℝ) (N : ℕ), 0 < γ → 0 < σ' → 0 < N → Even N → ∃ δ₀ : ℝ, 0 < δ₀ ∧
    ∀ (δ : ℝ) (M c : ℕ) (S : Set ℕ) (g : ℕ → ℝ), 0 < δ → δ ≤ δ₀ → Even M → (c+1)*N ≤ M →
      (∀ k ∈ S, Odd k) → Quiet δ Y (c*N) g →
        LevelUnder δ e ρ s U Y h K w S (c*N) N M g ∧ LevelKnot δ e ρ s U Y h x S (c*N) N M g ∧
          FirmChain δ e ρ s U Y h γ σ' S (c*N) N M g := by
  sorry

/-- **Firm windows are separated.** The nearly optimal chain of each of two close windows would
have no knot in the other one. -/
theorem firm_apart : ∀ e ρ s U Y : ℝ, 0 < e → e ≤ 1 → 0 < ρ → ρ ≤ 1 → 0 < s → s < U → 1 ≤ Y →
    ∃ h₀ : ℝ, 1 ≤ h₀ ∧ ∀ (h : ℝ) (N : ℕ), h₀ ≤ h → 0 < N → Even N → ∃ δ₀ : ℝ, 0 < δ₀ ∧
    ∀ (δ : ℝ) (M c c' : ℕ) (S : Set ℕ) (g : ℕ → ℝ) (u v : ℝ), 0 < δ → δ ≤ δ₀ → Even M → c < c' →
      (c'+1)*N ≤ M → (∀ k ∈ S, Odd k) → Quiet δ Y (c*N) g → Quiet δ Y (c'*N) g → u ∈ Ioo s U →
      v ∈ Ioo s U → Firm δ e ρ Y h S (c*N) N M u g → Firm δ e ρ Y h S (c'*N) N M v g →
        ρ/4 ≤ δ * ((c':ℝ)*N - c*N) := by
  sorry

/-! ## Part B. The level depends on the outside only -/

theorem lev_nonneg {δ : ℝ} (hδ : 0 < δ) (e ρ Y : ℝ) (S : Set ℕ) (a N M : ℕ) (u : ℝ) (g : ℕ → ℝ) :
    0 ≤ lev δ e ρ Y S a N M u g := by
  sorry

theorem lev_measurable {δ e : ℝ} (hδ : 0 < δ) (he : 0 < e) (ρ Y : ℝ) (S : Set ℕ) (a N M : ℕ) :
    Measurable fun p : ℝ × (ℕ → ℝ) => lev δ e ρ Y S a N M p.1 p.2 := by
  sorry

/-- The level does not change if the inside is replaced. The last step of the window stays. -/
theorem lev_bend {δ e : ℝ} (hδ : 0 < δ) (he : 0 < e) (ρ Y : ℝ) {S : Set ℕ} (hS : ∀ k ∈ S, Odd k)
    {N c M : ℕ} (hN : 0 < N) (hN2 : Even N) (hM : Even M) (hc : (c+1)*N ≤ M) (u : ℝ)
    (g h : ℕ → ℝ) :
    lev δ e ρ Y S (c*N) N M u (bend (c*N) (N-1) g h) = lev δ e ρ Y S (c*N) N M u g := by
  sorry

/-- The level does not depend on whether the window is coarse. -/
theorem lev_win {δ e : ℝ} (hδ : 0 < δ) (he : 0 < e) (ρ Y : ℝ) {S : Set ℕ} (hS : ∀ k ∈ S, Odd k)
    {N c M : ℕ} (hN : 0 < N) (hN2 : Even N) (hM : Even M) (hc : (c+1)*N ≤ M) (u : ℝ) (g : ℕ → ℝ) :
    lev δ e ρ Y (S ∪ win N c) (c*N) N M u g = lev δ e ρ Y S (c*N) N M u g := by
  sorry

/-! ## Part C. The mean over the inside. No chains occur here -/

theorem quiet_prob : ∀ Y : ℝ, 0 < Y → ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ (δ : ℝ) (a : ℕ), 0 < δ → δ ≤ δ₀ →
    gaussLaw.real {g | ¬ Quiet δ Y a g} ≤ δ^4 := by
  sorry

/-- **The only count.** The paths on the left of a and on the right of a+N are independent of the
cells of the window, and each of them stays under a line. So any function F of the window can be
taken along. The two factors are the heights of the highest point over W(a) and over W(a+N). -/
theorem under_count : ∀ K w : ℝ, 0 < K → 0 < w → ∃ K₁ δ₀ : ℝ, 0 < K₁ ∧ 0 < δ₀ ∧
    ∀ (δ : ℝ) (a N : ℕ) (F : (ℕ → ℝ) → ℝ≥0∞), 0 < δ → δ ≤ δ₀ → Even a → 0 < N → Even N →
      Measurable F → (∀ g g' : ℕ → ℝ, (∀ l, a ≤ l → l < a + N → g l = g' l) → F g = F g') →
        ∫⁻ g, {g | Under δ K w a N g}.indicator F g ∂gaussLaw ≤ ENNReal.ofReal (K₁ * δ) *
          ∫⁻ g, F g * ENNReal.ofReal ((1 + high a N g) *
            (1 + max 0 (high a N g - (psum g (a+N) - psum g a)))) ∂gaussLaw := by
  sorry

/-- The conclusions of `level_err` for the level m. live: the probability that the window passes
the level. near: it comes close to it and is not firm. y is relative to the length of a window. -/
def LevelErr (δ h T x y : ℝ) (a N : ℕ) (m : (ℕ → ℝ) → ℝ) : Prop :=
  let live := gaussLaw.real {g | m g < high a N g}
  let near := {g | m g ≤ high a N g + h ∧ highEven a N g ≤ m g + h}
  |∫ g, loss 0 (m g) (stepsFrom a g) (N-1) ∂gaussLaw - gammaTwo * live| ≤ y * (N*δ) ∧
  gaussLaw.real near ≤ y * (N*δ) ∧
  ∫ g, near.indicator (gap a N) g ∂gaussLaw ≤ y * (N*δ) ∧
  ∫ g, {g | m g + h < highEven a N g ∧ T < gap a N g}.indicator (gap a N) g ∂gaussLaw ≤
    x * live + y * (N*δ)

/-- **The mean over the inside**, for one level m that is a function of the outside. T depends only
on x. The error y needs a large N. -/
theorem level_err : ∀ x : ℝ, 0 < x → ∃ T : ℝ, 0 < T ∧ ∀ K w h Y : ℝ, 0 < K → 0 < w → 1 ≤ h →
    1 ≤ Y → ∀ y : ℝ, 0 < y → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 0 < N → Even N →
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ (δ : ℝ) (a : ℕ) (m : (ℕ → ℝ) → ℝ), 0 < δ → δ ≤ δ₀ → Even a →
      Measurable m → (∀ g, 0 ≤ m g) → (∀ g g', m (bend a (N-1) g g') = m g) →
      (∀ g, Quiet δ Y a g → m g < high a N g + h + 2 → Under δ K w a N g) →
        LevelErr δ h T x y a N m := by
  sorry

/-! ## Part D. Ties. This is what is left of Lemma 11 -/

/-- The interval k of H cells is tied: an allowed chain Q costs at most γ more than the optimal
chain and has another mean slope there. -/
def Tied (δ e : ℝ) (S : Set ℕ) (M H : ℕ) (γ σ' : ℝ) (g : ℕ → ℝ) (k : ℕ) : Prop :=
  ∃ Q : Finset ℕ, Part Q M ∧ (∀ q ∈ Q, q ∉ S) ∧ chainCost δ e g Q ≤ cost δ e S M g + γ ∧
    σ' * (H*δ) < |cellSlope δ (path δ g) Q (k*H) H -
      cellSlope δ (path δ g) (chain δ e S M g) (k*H) H|

/-- **Ties are rare.** Both chains belong to the same S. No windows occur. -/
theorem ties_rare : ∀ e r σ' y : ℝ, 0 < e → e ≤ 1 → 0 < r → r ≤ 1 → 0 < σ' → 0 < y →
    ∃ γ δ₀ : ℝ, 0 < γ ∧ 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → ∃ L : ℝ, ∀ (M H : ℕ) (S : Set ℕ),
      Even M → L ≤ δ*M → r/2 ≤ H*δ → H*δ ≤ r → (∀ k ∈ S, Odd k) →
        ∫⁻ g, (∑ k ∈ Finset.range (M/H), {g | Tied δ e S M H γ σ' g k}.indicator 1 g : ℝ≥0∞)
          ∂gaussLaw ≤ ENNReal.ofReal (y * (δ*M)) := by
  sorry

/-! ## Part E. The sums over the windows -/

/-- **Firm windows have a mild knot.** The size of the set of all u in (s, U) at which the window is
firm although the chain has no mild knot there, summed over the windows. This is the only use of
`ties_rare`, `FirmChain` and `firm_apart`. -/
theorem firm_missing : ∀ e U y : ℝ, 0 < e → e ≤ 1 → 0 < U → 0 < y → ∃ ρ₀ : ℝ, 0 < ρ₀ ∧
    ∀ ρ : ℝ, 0 < ρ → ρ ≤ ρ₀ → ∃ Y₀ : ℝ, 1 ≤ Y₀ ∧ ∀ Y s : ℝ, Y₀ ≤ Y → 0 < s → s < U →
    ∃ h₀ : ℝ, 1 ≤ h₀ ∧ ∀ (h : ℝ) (N : ℕ), h₀ ≤ h → 0 < N → Even N → ∃ δ₀ : ℝ, 0 < δ₀ ∧
    ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → ∃ L : ℝ, ∀ (m : ℕ) (S : Set ℕ), L ≤ δ*(N*m : ℕ) →
      (∀ k ∈ S, Odd k) →
        ∫⁻ g, ∑ c ∈ Finset.range m, volume {u | u ∈ Ioo s U ∧
          Firm δ e ρ Y h S (c*N) N (N*m) u g ∧
          ¬ ∃ i p j, Mild δ ρ Y (chain δ e S (N*m) g) (c*N) N g i p j} ∂gaussLaw ≤
            ENNReal.ofReal (y * (δ*(N*m : ℕ))) := by
  sorry

/-- The kinks of size between s and U in the window c, counted by the level: the integral over u of
the probability that the window passes the level of u. -/
def levelKink (δ e ρ Y s U : ℝ) (N m c : ℕ) (T : Finset ℕ) : ℝ :=
  ∫ u in s..U, gaussLaw.real
    {g | lev δ e ρ Y (odds N T) (c*N) N (N*m) u g < high (c*N) N g}

/-- It does not depend on whether c is in T. From `lev_win`. -/
theorem levelKink_win {δ e : ℝ} (hδ : 0 < δ) (he : 0 < e) (ρ Y s U : ℝ) {N m c : ℕ} (hN : 0 < N)
    (hN2 : Even N) (hc : c < m) (T : Finset ℕ) :
    levelKink δ e ρ Y s U N m c (insert c T) = levelKink δ e ρ Y s U N m c (T.erase c) := by
  sorry

/-- **9.12, all constants in their order.** x is the error, relative to √δ for the costs. e must be
small against x, because of the tax. The constants are chosen in the order U, ρ, s, Y, h, N, δ,
length. T is any set of coarse windows.
(1) The kinks counted by the level are half of all kinks (the other half is negative).
(2) From above: coarsening one more window, summed over the fine windows.
(3) From below: refining one window, summed over the coarse windows. -/
theorem window_sums : ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ x : ℝ, 0 < x → x ≤ 1 → ∀ e : ℝ, 0 < e → e ≤ c₀ * x^2 →
    e ≤ 1 → ∃ U ρ s Y : ℝ, 0 < ρ ∧ 0 < s ∧ s < U ∧ 1 ≤ Y ∧ ∃ N : ℕ, 0 < N ∧ Even N ∧
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → ∀ᶠ m : ℕ in atTop, ∀ T ⊆ Finset.range m,
      let ℓ := δ * (N*m : ℕ)
      let F := fun T => meanCost δ e (odds N T) (N*m)
      let J := fun c => levelKink δ e ρ Y s U N m c T
      |2 * ∑ c ∈ Finset.range m, J c - beta δ e (odds N T) (N*m) * ℓ| ≤ x * ℓ ∧
      ∑ c ∈ Finset.range m \ T, (F (insert c T) - F T) ≤
        √δ * (4 * gammaTwo * ∑ c ∈ Finset.range m \ T, J c + x * ℓ) ∧
      √δ * (4 * gammaTwo * ∑ c ∈ T, J c - x * ℓ) ≤ ∑ c ∈ T, (F T - F (T.erase c)) := by
  sorry

/-- **The derivative.** From `window_sums`, `winMean_mem` and `levelKink_win`. θ₀ is chosen before
e. -/
theorem slope_law : ∀ θ₀ ε : ℝ, 0 < θ₀ → θ₀ ≤ 1/2 → 0 < ε → ∃ e₀ : ℝ, 0 < e₀ ∧ e₀ ≤ 1 ∧
    ∀ e : ℝ, 0 < e → e ≤ e₀ → ∃ (δ₀ : ℝ) (N : ℕ), 0 < δ₀ ∧ 0 < N ∧ Even N ∧
    ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → ∀ᶠ m : ℕ in atTop, ∀ θ ∈ Icc θ₀ (1-θ₀),
      let F := fun T => meanCost δ e (odds N T) (N*m)
      |∑ c ∈ Finset.range m, winMean m θ (fun T => F (insert c T) - F (T.erase c)) -
        2 * gammaTwo * √δ * (δ*(N*m : ℕ)) * winMean m θ (fun T => beta δ e (odds N T) (N*m))| ≤
          ε * √δ * (δ*(N*m : ℕ)) := by
  sorry

/-- **Proposition 4.** From `slope_law`, `winMean_deriv`, `ends_small_all` and `dgap_cost`. -/
theorem local_law : LocalLaw := by
  sorry

end OracleCount.PhiFinite
