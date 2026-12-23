module

public import GeneralPilot.Bernstein
public import GeneralPilot.Cosine
public import SharpRisk.DyadicPool

/-! # All five pilot families in one cross-validation

The menu is deterministic at each sample size. Bandwidth and order
follow the formulas in sim/linear_time/pilots.mjs. All scores and grid
fits in this theorem are exact real minimizations.
-/

open MeasureTheory Set Real
noncomputable section
@[expose] public section
namespace OracleCount.SharpRisk
open GeneralPilot

inductive Family
  | spline | cosineSeries | histogram | gaussian | bernsteinMix
  deriving Fintype

def five : Family → ℕ → ℝ → ℝ → ℝ
  | .spline => hatKernel
  | .cosineSeries => fun J => seriesKernel cosine (fun _ => 1) J
  | .histogram => regular
  | .gaussian => fun J => seriesKernel cosine (gaussWeight J) (gaussCut J)
  | .bernsteinMix => fun J => bernstein (4 * J^2)

theorem five_cols (a : Family) (J : ℕ) (t : ℝ) : MemLp (fun x => five a J x t) 2 unitVol := by
  cases a with
  | spline => exact hatSum_memLp J _
  | histogram => exact regular_col J t
  | cosineSeries => exact Series.column cosine_cont _ _ t
  | gaussian => exact Series.column cosine_cont _ _ t
  | bernsteinMix => exact bernstein_col _ t

theorem five_good (a : Family) (J : ℕ) (hJ : 0 < J) :
    GoodKernel 1 ((4 + 72 / π) * (J:ℝ)^2) (five a J) := by
  have hj : (1:ℝ) ≤ J := by exact_mod_cast hJ
  have hlin : (4:ℝ) * J ≤ 4 * (J:ℝ)^2 := by nlinarith
  have hsq : (4:ℝ) * (J:ℝ)^2 ≤ (4 + 72 / π) * (J:ℝ)^2 :=
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (sq_nonneg _)
  cases a with
  | spline => exact relaxColumn (hatKernel_good' hJ) (hlin.trans hsq)
  | histogram => exact relaxColumn (regular_good hJ) ((by linarith : (J:ℝ) ≤ 4 * J).trans
      (hlin.trans hsq))
  | cosineSeries =>
    refine relaxColumn (cosine_good (w := fun _ => 1) (by simp) J) ?_
    exact (by linarith : 2 * ((J:ℝ)+1) ≤ 4 * J).trans (hlin.trans hsq)
  | gaussian =>
    refine relaxColumn (cosine_good (gaussWeight_mem J) (gaussCut J)) ?_
    have hc : (gaussCut J:ℝ) < 36 * (J:ℝ) / π + 1 := Nat.ceil_lt_add_one (by positivity)
    calc
      _ ≤ (4 + 72 / π) * J := by
        rw [add_mul, div_mul_eq_mul_div]
        rw [div_eq_mul_inv] at hc ⊢
        linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
  | bernsteinMix =>
    refine relaxColumn (bernstein_good (by positivity : 0 < 4 * J^2)) ?_
    push_cast
    exact hsq

theorem five_ok (b : ℕ) : MenuOK (dyadicPool five b) :=
  dyadic_ok b (D := 4 + 72 / π) (by positivity) five_good (fun a J _ => five_cols a J)

/-- A single sample-only choice, for every fixed H¹ density. -/
theorem five_sharp (b : ℕ) :
    ∃ s B, SharpPooledRule (dyadicPool five b) (poolGrid b) s B :=
  dyadic_sharp (five_ok b) .spline rfl

end OracleCount.SharpRisk
