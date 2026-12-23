module

public import PhiFinite.Corollary
public import GridGeneral.BestPhi

/-! # Definitions for the stages 6 to 10

See `oracle/notes/phi-law-finite.md`, sections 1, 3 and 9. Units as in `PhiFinite.Defs`. The fine
mesh has the width δ = 1/(2r), and the length is ℓ = δM. -/

open MeasureTheory ProbabilityTheory Set Filter
@[expose] public section
noncomputable section
namespace OracleCount.PhiFinite
open SharpRisk MeshExcess

/-- D(r) of section 1. -/
def dgap (r : ℝ) : ℝ := √r * (GridGeneral.phi r - GridGeneral.phi (2*r))

/-- The optimal chain P(S) on M cells. S is a set of forbidden odd points. -/
def chain (δ e : ℝ) (S : Set ℕ) (M : ℕ) (g : ℕ → ℝ) : Finset ℕ :=
  pts (finCost δ e (wall δ e S M g) g) M

/-- β(S): the mean of Σ |κ| over the interior knots of P(S), per unit length. -/
def beta (δ e : ℝ) (S : Set ℕ) (M : ℕ) : ℝ :=
  (∫ g, kinkSum δ g (chain δ e S M g) (fun _ _ _ => True) ∂gaussLaw) / (δ * M)

/-- The points that are forbidden if the windows in T are coarse. The window c has the cells cN, …,
cN + N - 1. N is even, so an odd point is in the interior of its window. -/
def odds (N : ℕ) (T : Finset ℕ) : Set ℕ := {k | Odd k ∧ k / N ∈ T}

/-- The mean of F(T), if each of the windows 0, …, m-1 is in T with probability θ, independently. -/
def winMean (m : ℕ) (θ : ℝ) (F : Finset ℕ → ℝ) : ℝ :=
  ∑ T ∈ (Finset.range m).powerset, θ^T.card * (1 - θ)^(m - T.card) * F T

end OracleCount.PhiFinite
