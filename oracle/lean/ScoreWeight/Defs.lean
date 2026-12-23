module

public import GridGeneral

/-! # Long menus of allowed knots: definitions

A menu has about l n^{1/3} allowed knots with density ρ. Its limit constant is `placeRisk f f' ρ l`.
The best histogram with free knots has the constant `freeConst f`. -/

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.ScoreWeight
open GridGeneral SharpRisk

/-- J = ∫ f^(1/3) |f'|^(2/3) = ∫ f |f'/f|^(2/3). -/
def scoreJ (f : ℝ → ℝ) : ℝ := ∫ x in (0:ℝ)..1, (f x)^(1/3:ℝ) * |deriv f x|^(2/3:ℝ)

/-- The score weight, a density on [0,1]. -/
def scoreDens (f : ℝ → ℝ) (x : ℝ) : ℝ := (f x)^(1/3:ℝ) * |deriv f x|^(2/3:ℝ) / scoreJ f

/-- The score weight with a uniform share l^(-1/2). -/
def scoreMix (f : ℝ → ℝ) (l x : ℝ) : ℝ := (1 - 1/√l) * scoreDens f x + 1/√l

/-- The limit constant of the best histogram with free knots. -/
def freeConst (f : ℝ → ℝ) : ℝ := sharpC * ∫ x in (0:ℝ)..1, (f x * |deriv f x|)^(2/3:ℝ)

/-- The excess of a mesh over free knots has an exact asymptotic order.
Proved for one c > 0 in `PhiFinite/LawFinal.lean`. -/
def PhiLaw (c : ℝ) : Prop := Tendsto (fun r : ℝ => √r * (GridGeneral.phi r - sharpC)) atTop (𝓝 c)

/-- The excess of a mesh over free knots has the order r^(-1/2). -/
def PhiOrder (c₁ c₂ : ℝ) : Prop := ∀ r : ℝ, 1 ≤ r →
  c₁/√r ≤ GridGeneral.phi r - sharpC ∧ GridGeneral.phi r - sharpC ≤ c₂/√r

end OracleCount.ScoreWeight
