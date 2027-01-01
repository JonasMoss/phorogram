module

public import CountClt.Class
public import CountClt.Splits
public import SharpCount.MeshCost
import Mathlib.Tactic

/-! # Definitions for the limit of the variance

See section 10 of `oracle/notes/clt-lean.md`. At the point x the unit of length is
ℓ = (f/(n f'²))^{1/3}, and n f ℓ observations are expected in one unit. A window has L units. Its
count is compared with a function of the numbers of observations in k equal cells. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.CLT
open GeneralPilot SharpRisk SharpCount SharpCount.Mesh OracleCount.AlmostSure

/-- A density of the class with a continuous derivative g. Only the values on [0,1] matter. -/
structure Smooth (f g : ℝ → ℝ) : Prop where
  cont : Continuous f
  sloped : Sloped f
  deriv_cont : Continuous g
  prim : ∀ x ∈ Icc (0:ℝ) 1, f x = f 0 + ∫ z in (0:ℝ)..x, g z

/-- The unit of length at x. -/
def unitLen (f g : ℝ → ℝ) (n : ℕ) (x : ℝ) : ℝ := (f x/(n*g x^2))^(1/3:ℝ)

/-- The expected number of observations in one unit at x. -/
def unitMass (f g : ℝ → ℝ) (n : ℕ) (x : ℝ) : ℝ := n*f x*unitLen f g n x

/-- Windows with L units of length in the limit. -/
structure WinSeq (f g : ℝ → ℝ) (L : ℝ) (u v : ℕ → ℝ) : Prop where
  low : ∀ n, 0 ≤ u n
  lt : ∀ n, u n < v n
  high : ∀ n, v n ≤ 1
  len : Tendsto (fun n => (v n - u n)/unitLen f g n (u n)) atTop (𝓝 L)

/-- The slope of the least cost in the tilt, from the right. -/
def tiltUp (a η δ : ℝ) (k : ℕ) (g : ℕ → ℝ) : ℝ :=
  (best (til a δ η (path δ g)) 0 k - best (cst δ (path δ g)) 0 k)/η

/-- The centred counts of k equal cells of [u,v), with one common factor and the sign of the
slope. -/
def winNoise (f g : ℝ → ℝ) (n : ℕ) (u v : ℝ) (k : ℕ) (w : Batch) (i : ℕ) : ℝ :=
  SignType.sign (g u) * (cnt w (u+i*((v-u)/k)) (u+(i+1)*((v-u)/k)) -
    n*∫ x in (u+i*((v-u)/k))..(u+(i+1)*((v-u)/k)), f x)/√(n*(∫ x in u..v, f x)/k)

/-- A partition of [0,1) with the knots u and v that is optimal between them, up to e. -/
structure WinFit (f : ℝ → ℝ) {n : ℕ} (X : Fin n → ℝ) (u v e : ℝ) (B : Bins) : Prop where
  part : FreePartition B
  left : SharpRisk.IsKnot B u
  right : SharpRisk.IsKnot B v
  near : ∀ Q, PartOn u v Q → n*sqErr f X B u v ≤ winCost f n (draw n X) Q + e

/-- Number of occupied bins between u and v. -/
def occIn {n : ℕ} (X : Fin n → ℝ) (u v : ℝ) (B : Bins) : ℕ :=
  (B.filter fun e => u ≤ e.1 ∧ e.2 ≤ v ∧ 0 < sampleMass X e.1 e.2).card

end OracleCount.CLT
