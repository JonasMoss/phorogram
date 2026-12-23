module

public import PhiFinite.LawMain
public import PhiFinite.LossDefs
public import PhiFinite.CellsDefs

/-! # Definitions for the stages 8 and 9

See `oracle/notes/phi-law-finite.md`, section 9. The window c has the cells cN, …, cN+N-1. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
@[expose] public section
noncomputable section
namespace OracleCount.PhiFinite
open SharpRisk MeshExcess
open SharpCount.Mesh (path cellSlope)

/-- V(S): the least F_* of the chains that avoid S. -/
def cost (δ e : ℝ) (S : Set ℕ) (M : ℕ) (g : ℕ → ℝ) : ℝ := opt (finCost δ e (wall δ e S M g) g) M

/-- The mean of V(S). -/
def meanCost (δ e : ℝ) (S : Set ℕ) (M : ℕ) : ℝ := ∫ g, cost δ e S M g ∂gaussLaw

/-- The change of the slope at p, for the knots i < p < j. -/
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

/-! ### The claims about one window -/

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

/-- The interval k of H cells is tied: an allowed chain Q costs at most γ more than the optimal
chain and has another mean slope there. -/
def Tied (δ e : ℝ) (S : Set ℕ) (M H : ℕ) (γ σ' : ℝ) (g : ℕ → ℝ) (k : ℕ) : Prop :=
  ∃ Q : Finset ℕ, Part Q M ∧ (∀ q ∈ Q, q ∉ S) ∧ chainCost δ e g Q ≤ cost δ e S M g + γ ∧
    σ' * (H*δ) < |cellSlope δ (path δ g) Q (k*H) H -
      cellSlope δ (path δ g) (chain δ e S M g) (k*H) H|

/-- The kinks of size between s and U in the window c, counted by the level: the integral over u of
the probability that the window passes the level of u. -/
def levelKink (δ e ρ Y s U : ℝ) (N m c : ℕ) (T : Finset ℕ) : ℝ :=
  ∫ u in s..U, gaussLaw.real
    {g | lev δ e ρ Y (odds N T) (c*N) N (N*m) u g < high (c*N) N g}

end OracleCount.PhiFinite
