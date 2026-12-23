module

public import LineUpper.Sublinear
public import LineUpper.Interval
public import LineRisk.WindowLine
public import SharpCount.Contents
public import SharpCount.SharpCountMain

/-! # The number of bins on the line and the half-line: definitions

The interval J is the line or [0,∞). A fit has finitely many bounded disjoint bins that start in J
and contain all observations. The histogram is zero elsewhere. Densities are zero outside J. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.LineCount
variable {f : ℝ → ℝ} {n : ℕ} {X : Fin n → ℝ} {J : Set ℝ} {B : Bins}

/-- Fits with all bins in J. -/
def FitIn (J : Set ℝ) (X : Fin n → ℝ) (B : Bins) : Prop := LineFit X B ∧ ∀ e ∈ B, e.1 ∈ J

/-- The loss is within τ of the least loss of such fits. -/
def NearIn (J : Set ℝ) (f : ℝ → ℝ) (X : Fin n → ℝ) (τ : ℝ) (B : Bins) : Prop :=
  FitIn J X B ∧ ∀ C, FitIn J X C → lineLoss f X B ≤ lineLoss f X C + τ

theorem nearIn_univ {τ : ℝ} : NearIn univ f X τ B ↔ LineNear f X τ B := by
  simp [NearIn, FitIn, LineNear]

/-- Densities in H¹(J), where J is the line or [0,∞). -/
structure H1On (J : Set ℝ) (f : ℝ → ℝ) : Prop where
  shape : J = univ ∨ J = Ici 0
  density : SquareDensity f
  zero : ∀ x ∉ J, f x = 0
  ac : ∀ a ∈ J, ∀ b, a ≤ b → AbsolutelyContinuousOnInterval f a b
  deriv_sq : IntegrableOn (fun x => deriv f x ^ 2) J

theorem _root_.OracleCount.LineH1.h1On (h : LineH1 f) : H1On univ f :=
  ⟨.inl rfl, h.density, fun x hx => (hx (mem_univ x)).elim, fun a _ b _ => h.ac a b,
    h.deriv_sq.integrableOn⟩

/-- The tails are monotone, and some positive moment is finite. -/
structure Tame (f : ℝ → ℝ) : Prop where
  right : ∃ R : ℝ, AntitoneOn f (Ici R)
  left : ∃ R : ℝ, MonotoneOn f (Iic R)
  moment : ∃ δ : ℝ, 0 < δ ∧ Integrable fun x => |x|^δ * f x

/-- The outer probability of the exceptional samples tends to zero. -/
def LWHP (f : ℝ → ℝ) (P : ∀ n : ℕ, (Fin n → ℝ) → Prop) : Prop :=
  Tendsto (fun n : ℕ => sampleLaw n (tailLaw f) {X | ¬ P n X}) atTop (𝓝 0)

/-- The limit of m n^{-2/3} up to the constant `countC`. -/
def rate (f : ℝ → ℝ) (x : ℝ) : ℝ := (f x * |deriv f x|)^(1/3:ℝ)

/-- The number of occupied bins and their contents are close to the limits. -/
def CountLaw (f : ℝ → ℝ) (ε : ℝ) (X : Fin n → ℝ) (B : Bins) : Prop :=
  |(occupied X B : ℝ) / (n:ℝ)^(2/3:ℝ) - SharpCount.countC * ∫ x, rate f x| ≤ ε ∧
    0 < occupied X B ∧
    Summable (fun k : ℕ => |(sizeCount X B (k+1) : ℝ) / occupied X B - borelMass (k+1)|) ∧
    ∑' k : ℕ, |(sizeCount X B (k+1) : ℝ) / occupied X B - borelMass (k+1)| ≤ ε

end OracleCount.LineCount
