# Few knots, and the spline almost surely: contracts for Lean

Tasks A and B of [next-plan.md](../next-plan.md). The statements were elaborated with `sorry` as proof. They are targets, not results. The library for A is `oracle/lean/FewKnots`, for B `oracle/lean/SplineSure`.

```lean
import Budget.Defs
import GridGeneral
import AlmostSure.FinalSpline
import SharpCount
open MeasureTheory Set Filter OracleCount OracleCount.SharpRisk OracleCount.GeneralPilot
open OracleCount.Budget OracleCount.AlmostSure
open scoped Topology
variable {f : ℝ → ℝ}

/-- A1. Few knots chosen from the sample: only the bias of the best step function remains. -/
theorem few_free (h : H1Density f) {K : ℕ → ℕ} (hK : Tendsto K atTop atTop)
    (hs : Tendsto (fun n : ℕ => (K n:ℝ) / (n:ℝ)^(1/3:ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (K n:ℝ)^2 * ∫ X, budgetLoss f X (K n) ∂GeneralPilot.sampleLaw f n) atTop
      (𝓝 ((∫ x in (0:ℝ)..1, |deriv f x|^(2/3:ℝ))^3 / 12)) := sorry

/-- A2. The same for K cells with knots fixed in advance with density r. -/
theorem few_menu (h : H1Density f) {K : ℕ → ℕ} (hK : Tendsto K atTop atTop)
    (hs : Tendsto (fun n : ℕ => (K n:ℝ) / (n:ℝ)^(1/3:ℝ)) atTop (𝓝 0))
    {r : ℝ → ℝ} {c : ℝ} (hc : 0 < c) (hr : GridGeneral.Placement r c) :
    Tendsto (fun n : ℕ => (K n:ℝ)^2 *
      ∫ X, SharpRisk.knotLoss f X (GridGeneral.placed r (K n)) ∂GeneralPilot.sampleLaw f n) atTop
      (𝓝 ((∫ x in (0:ℝ)..1, (deriv f x)^2 / (r x)^2) / 12)) := sorry

/-- B. The cross-validated spline is close almost surely. -/
theorem cvSpline_close_ae (h : H1Density f)
    {s : ∀ n : ℕ, (Fin n → ℝ) → Fin (top n + 1)} (hs : ∀ n j, MeasurableSet {X | s n X = j})
    (hmin : ∀ n X j, cvScore (cand n (s n X)) X ≤ cvScore (cand n j) X) :
    ∀ᵐ ω ∂seqLaw f, Tendsto (fun n : ℕ =>
      (n:ℝ)^(2/3:ℝ) * sqDist (cvSpline n (s n) (first n ω)) f) atTop (𝓝 0) := sorry

/-- B, final form: one rule from the sample, with the sharp loss, count and contents, almost surely. -/
theorem data_driven_ae : ∃ s B, SharpCount.FittedRule s B ∧ ∀ f : ℝ → ℝ, H1Density f →
    ∀ᵐ ω ∂seqLaw f,
      Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * histLoss f (first n ω) (B n (first n ω))) atTop
        (𝓝 (SharpRisk.sharpC * ∫ x in (0:ℝ)..1, (f x * |deriv f x|)^(2/3:ℝ))) ∧
      Tendsto (fun n : ℕ => (occupied (first n ω) (B n (first n ω)) : ℝ) / (n:ℝ)^(2/3:ℝ)) atTop
        (𝓝 (SharpCount.countC * ∫ x in (0:ℝ)..1, (f x * |deriv f x|)^(1/3:ℝ))) ∧
      ((∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) → Tendsto (fun n => ∑' k : ℕ,
        |(sizeCount (first n ω) (B n (first n ω)) (k+1) : ℝ) /
          occupied (first n ω) (B n (first n ω)) - borelMass (k+1)|) atTop (𝓝 0)) := sorry
```
