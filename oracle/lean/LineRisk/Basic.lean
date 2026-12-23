module

public import LineUpper.Sublinear
public import KernelPilot.Oracle
public import SharpRisk.Constant

/-! # The sharp risk on the line: definitions

Densities are `LineH1`: f and f' are square integrable on ℝ. Fits are `LineFit`: finitely many
disjoint finite bins that contain all observations. The histogram is zero elsewhere. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.LineRisk
open SharpRisk

/-- All end points of bins lie in S. -/
def KnotsIn (S : Set ℝ) (B : Bins) : Prop := ∀ e ∈ B, e.1 ∈ S ∧ e.2 ∈ S

/-- S leaves no gap longer than d in [-K,K], and no gap longer than w anywhere. -/
structure LineFine (S : Set ℝ) (d K w : ℝ) : Prop where
  middle : ∀ z, d - K ≤ z → z ≤ K → (S ∩ Icc (z-d) z).Nonempty
  line : ∀ z, (S ∩ Icc (z-w) z).Nonempty

/-- B has knots in S and fits g within τ of the best such histogram. -/
def LineKnotFit {n : ℕ} (g : ℝ → ℝ) (X : Fin n → ℝ) (S : Set ℝ) (τ : ℝ) (B : Bins) : Prop :=
  LineFit X B ∧ KnotsIn S B ∧
    ∀ C, LineFit X C → KnotsIn S C → lineLoss g X B ≤ lineLoss g X C + τ

/-- The limit of the scaled oracle risk. -/
def lineLimit (f : ℝ → ℝ) : ℝ := sharpC * ∫ x, (f x * |deriv f x|)^(2/3:ℝ)

/-- A pilot with integrated squared error o(n^{-2/3}) in mean. -/
structure LinePilotRisk (f : ℝ → ℝ) (g : ∀ n : ℕ, (Fin n → ℝ) → ℝ → ℝ) : Prop where
  l2 : ∀ n X, MemLp (g n X) 2 volume
  int : ∀ᶠ n in atTop, Integrable (fun X => ∫ x, (g n X x - f x)^2) (sampleLaw n (tailLaw f))
  lim : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) *
    ∫ X, (∫ x, (g n X x - f x)^2) ∂sampleLaw n (tailLaw f)) atTop (𝓝 0)

/-- The knots of a grid with centre a and scale s: spacing sε in a window of radius sM, and
spacing sh outside. -/
def scaleKnots (a s ε M h : ℝ) : Set ℝ :=
  {x | |x - a| ≤ s*M ∧ ∃ k : ℤ, x = a + s*ε*k} ∪ {x | ∃ k : ℕ, x = a + s*(M + h*k)} ∪
    {x | ∃ k : ℕ, x = a - s*(M + h*k)}

end OracleCount.LineRisk
