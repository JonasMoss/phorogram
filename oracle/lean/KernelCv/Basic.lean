module

public import LineRisk.Basic
public import GeneralPilot.Basic

/-! # Cross-validated kernel pilots on the line and the half-line: definitions

The estimate with kernel K is `linPilot K X`, the mean of K(x, Xᵢ). On the line K is `scaled k b`,
on [0,∞) it is `reflected k b`. The width b is one of 1, 1/2, 1/4, …, down to about 1/n. The width
is chosen by least-squares cross-validation on the same sample (`CvSelect`). -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.KernelCv
open GeneralPilot

/-- A symmetric probability density with finite second moment and finite ∫ k². -/
structure SymKernel (k : ℝ → ℝ) : Prop where
  meas : Measurable k
  nonneg : ∀ u, 0 ≤ k u
  even : ∀ u, k (-u) = k u
  mass : ∫ u, k u = 1
  sq : Integrable fun u => k u ^ 2
  moment : Integrable fun u => u ^ 2 * k u

/-- The kernel of width b: k((x-t)/b)/b. -/
def scaled (k : ℝ → ℝ) (b x t : ℝ) : ℝ := k ((x - t) / b) / b

/-- The kernel of width b on [0,∞), reflected at 0. -/
def reflected (k : ℝ → ℝ) (b x t : ℝ) : ℝ := scaled k b x t + scaled k b x (-t)

/-- The widths 1, 1/2, 1/4, …. -/
def width (j : ℕ) : ℝ := (1/2 : ℝ) ^ j

/-- The number of candidate widths. The smallest is at least 1/n for n ≥ 1. -/
def levels (n : ℕ) : ℕ := Nat.log 2 n + 1

/-- The leave-one-out least-squares score of the estimate with kernel K, for the loss in L²(μ). -/
def scoreOn (μ : Measure ℝ) {n : ℕ} (K : ℝ → ℝ → ℝ) (X : Fin n → ℝ) : ℝ :=
  (∫ x, linPilot K X x ^ 2 ∂μ) -
    2 / ((n:ℝ) * (n - 1)) * ∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag, K (X p.1) (X p.2)

/-- s chooses, measurably, a width with the smallest score. -/
structure CvSelect (μ : Measure ℝ) (K : ℝ → ℝ → ℝ → ℝ) (n : ℕ)
    (s : (Fin n → ℝ) → Fin (levels n)) : Prop where
  meas : ∀ j, MeasurableSet {X | s X = j}
  min : ∀ X (j : Fin (levels n)), scoreOn μ (K (width (s X))) X ≤ scoreOn μ (K (width j)) X

/-- The estimate with the selected width. -/
def cvPilot (K : ℝ → ℝ → ℝ → ℝ) (n : ℕ) (s : (Fin n → ℝ) → Fin (levels n)) (X : Fin n → ℝ) :
    ℝ → ℝ := linPilot (K (width (s X))) X

/-! ### The half-line -/

/-- Lebesgue measure on [0,∞). -/
def halfVol : Measure ℝ := volume.restrict (Ici 0)

/-- Probability densities in H¹[0,∞). The value f(0) may be positive. Values of f at negative
arguments play no role. -/
structure HalfH1 (f : ℝ → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ x → 0 ≤ f x
  ac : ∀ b, 0 ≤ b → AbsolutelyContinuousOnInterval f 0 b
  total : ∫ x in Ici 0, f x = 1
  sq : IntegrableOn (fun x => f x ^ 2) (Ici 0)
  deriv_sq : IntegrableOn (fun x => deriv f x ^ 2) (Ici 0)

/-- The law with density f on [0,∞). -/
def halfLaw (f : ℝ → ℝ) : Measure ℝ :=
  (volume.restrict (Ici 0)).withDensity fun x => ENNReal.ofReal (f x)

/-- A pilot on [0,∞) with integrated squared error o(n^{-2/3}) in mean. -/
structure HalfPilotRisk (f : ℝ → ℝ) (g : ∀ n : ℕ, (Fin n → ℝ) → ℝ → ℝ) : Prop where
  l2 : ∀ n X, MemLp (g n X) 2 (volume.restrict (Ici 0))
  int : ∀ᶠ n in atTop, Integrable (fun X => ∫ x in Ici 0, (g n X x - f x)^2)
    (sampleLaw n (halfLaw f))
  lim : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) *
    ∫ X, (∫ x in Ici 0, (g n X x - f x)^2) ∂sampleLaw n (halfLaw f)) atTop (𝓝 0)

end OracleCount.KernelCv
