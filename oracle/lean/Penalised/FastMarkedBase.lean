module
public import Penalised.FastPowerLoss
public import Penalised.FastRawMeas
public import Penalised.FastShapePacking
import Mathlib.Tactic

/-! Realized short-bin divergence. The power-zero fit receives the
prescribed 1/n mixture with the uniform density. -/

noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.MarkedBase
open Real Set MeasureTheory Classical

variable {n : ℕ}

def mix (γ : ℝ) (n : ℕ) := if γ = 0 then 1/(n:ℝ) else 0

def cell (γ : ℝ) (f : ℝ → ℝ) (X : Fin n → ℝ) (e : ℝ × ℝ) :=
  ∫ t in e.1..e.2, powerDev γ (f t) (mixHeight (mix γ n) (sampleHeight X e.1 e.2))

def bins (D : Bins) (d : ℝ) (J : Set ℝ) :=
  D.filter fun e => e.2-e.1 ≤ d ∧ e.1 ∈ J

theorem mem_bins {J : Set ℝ} {D : Bins} {e : ℝ × ℝ} {d : ℝ} :
    e ∈ bins D d J ↔ e ∈ D ∧ e.2-e.1 ≤ d ∧ e.1 ∈ J := Finset.mem_filter

def loss (γ : ℝ) (f : ℝ → ℝ) (X : Fin n → ℝ) (D : Bins) (d : ℝ) (J : Set ℝ) :=
  ∑ e ∈ bins D d J, cell γ f X e

def expected (γ : ℝ) (f : ℝ → ℝ) (μ : Measure (Fin n → ℝ))
    (fit : (Fin n → ℝ) → Bins) (h L : ℝ) (J : Set ℝ) :=
  ∫ X, h*((n:ℝ)/L)*loss γ f X (fit X) (h/L^6) J ∂μ

end OracleCount.Penalised.Extreme.Fast.MarkedBase
