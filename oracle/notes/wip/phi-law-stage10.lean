import PhiFinite.Corollary
import ScoreWeight

/-! # Statements for stage 10 of `oracle/notes/phi-law-finite.md`: the reduction, section 3

Scratch file. All proofs are `sorry`. `LocalLaw` is Proposition 4 and `KinksAgree` is Proposition 5.
The final theorem is `phi_law_of`: the two together give `PhiLaw c` for some c > 0.

`GridGeneral.phi r` is the cost per unit length on a mesh of width 1/r. The fine mesh of the note
has the width δ = 1/(2r). So φ(2r) belongs to δ and φ(r) to the even points, and
D(r) = √r (φ(r) - φ(2r)). Lengths are counted in cells of the fine mesh, ℓ = δM. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
noncomputable section
namespace OracleCount.PhiFinite
open SharpRisk MeshExcess

/-! ## Definitions -/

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

/-- γ₂, as in the file for stage 7. Remove this one when `PhiFinite` has it. -/
def gammaTwo : ℝ := (∑' j : ℕ, (1 / √(2*j+1) - 1 / √(2*j+2))) / √(2 * Real.pi)

/-- **Proposition 4.** For each tolerance some penalty e and some even window size N are good for
all fine meshes, on m windows if m is large. How large depends on δ too. -/
def LocalLaw : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (e δ₀ : ℝ) (N : ℕ), 0 < e ∧ e ≤ 1 ∧ 0 < δ₀ ∧ 0 < N ∧ Even N ∧
    ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → ∀ᶠ m : ℕ in atTop,
      |dgap (1 / (2*δ)) - 2 * √(1/2) * gammaTwo *
        ∫ θ in (0:ℝ)..1, winMean m θ fun T => beta δ e (odds N T) (N*m)| ≤ ε

/-- **Proposition 5.** On fine meshes with a rational ratio β depends neither on the mesh nor on the
forbidden points, up to ε, if the length is large. How large depends on the two meshes. -/
def KinksAgree : Prop :=
  ∀ e ε : ℝ, 0 < e → e ≤ 1 → 0 < ε → ∃ δ₀ : ℝ, 0 < δ₀ ∧
    ∀ (δ δ' : ℝ) (a a' : ℕ), 0 < δ → δ ≤ δ₀ → 0 < δ' → δ' ≤ δ₀ → 0 < a → 0 < a' →
      δ * a = δ' * a' → ∃ L : ℝ, ∀ (M M' : ℕ) (S S' : Set ℕ), Even M → Even M' →
        δ * M = δ' * M' → L ≤ δ * M → (∀ k ∈ S, Odd k) → (∀ k ∈ S', Odd k) →
          |beta δ e S M - beta δ' e S' M'| ≤ ε

/-! ## The mean over the windows -/

theorem winMean_const (m : ℕ) (θ x : ℝ) : winMean m θ (fun _ => x) = x := by
  sorry

theorem winMean_near {m m' : ℕ} {θ x : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) {F F' : Finset ℕ → ℝ}
    (h : ∀ T T', |F T - F' T'| ≤ x) : |winMean m θ F - winMean m' θ F'| ≤ x := by
  sorry

theorem winMean_continuous (m : ℕ) (F : Finset ℕ → ℝ) : Continuous fun θ => winMean m θ F := by
  sorry

/-! ## The reduction -/

theorem dgap_cont : ContinuousOn dgap (Ioi 0) := by
  sorry

/-- The two values of β cancel. For meshes with a rational ratio take a common length. -/
theorem dgap_ratio (h4 : LocalLaw) (h5 : KinksAgree) : ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧
    ∀ (r r' : ℝ) (a a' : ℕ), R ≤ r → R ≤ r' → 0 < a → 0 < a' → r * a = r' * a' →
      |dgap r - dgap r'| ≤ ε := by
  sorry

/-- All pairs, by continuity. -/
theorem dgap_cauchy (h4 : LocalLaw) (h5 : KinksAgree) : ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧
    ∀ r r' : ℝ, R ≤ r → R ≤ r' → |dgap r - dgap r'| ≤ ε := by
  sorry

/-- **Proposition 3.** -/
theorem dgap_limit (h4 : LocalLaw) (h5 : KinksAgree) : ∃ b : ℝ, Tendsto dgap atTop (𝓝 b) := by
  sorry

/-- One halving after the other. -/
theorem phi_sum {r : ℝ} (hr : 1 ≤ r) :
    HasSum (fun j : ℕ => (1/√2)^j * dgap (2^j * r)) (√r * (GridGeneral.phi r - sharpC)) := by
  sorry

theorem law_of_gap {b : ℝ} (h : Tendsto dgap atTop (𝓝 b)) :
    ScoreWeight.PhiLaw (b / (1 - 1/√2)) := by
  sorry

/-- The limit is positive, by `mesh_excess_lower`. -/
theorem law_pos {c : ℝ} (h : ScoreWeight.PhiLaw c) : 0 < c := by
  sorry

/-- **The reduction.** -/
theorem phi_law_of (h4 : LocalLaw) (h5 : KinksAgree) :
    ∃ c : ℝ, 0 < c ∧ ScoreWeight.PhiLaw c := by
  sorry

end OracleCount.PhiFinite
