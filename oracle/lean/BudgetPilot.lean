module

public import BudgetPilot.Risk
public import GeneralPilot.Spline
import Mathlib.Tactic

/-! One data-driven family attaining the compact histogram budget curve. -/

open MeasureTheory Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.BudgetPilot
open GeneralPilot

/-- Use cross-validation once, then fit empirical histograms to that spline
under each hard cap. The selectors are common to all densities and budgets.
See `Sharp` for the risk limit and the simultaneous excess assertion. -/
theorem data_driven_budget :
    ∃ (s : ∀ n : ℕ, (Fin n → ℝ) → Fin (top n + 1)) (B : Rule),
      (∀ n j, MeasurableSet {X | s n X = j}) ∧
      (∀ n X j, cvScore (cand n (s n X)) X ≤ cvScore (cand n j) X) ∧
      Fits (fun n => cvSpline n (s n)) B (fun n => (max n 1 : ℝ)^(-3:ℝ)) ∧
      ∀ f : ℝ → ℝ, H1Density f → ∀ l : ℝ, 0 < l → Sharp B f l := by
  choose s hs hmin using fun n : ℕ => exists_cv_index (K := cand n)
    (fun j => (hatKernel_cont (2^(j:ℕ))).measurable) n
  let τ (n : ℕ) : ℝ := (max n 1 : ℝ)^(-3:ℝ)
  have h0 (n) : 0 < τ n := by positivity
  have hτ : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * τ n) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => (n:ℝ)^(-(7/3):ℝ)) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
    simp only [τ, max_eq_left hn']
    rw [← Real.rpow_add (by linarith)]; norm_num
  have hl2 (n) : L2Pilot (cvSpline n (s n)) := l2Pilot_hatSum fun _ => cvSpline_coef (hs n) _
  obtain ⟨B,hB⟩ := exists_fits hl2 (fun _ _ => hatSum_cont _ _) h0
  exact ⟨s,B,hs,hmin,hB,fun _ h _ hl =>
    hB.sharp h (cvSpline_risk h hs hmin) (fun n => (h0 n).le) hτ hl⟩

end OracleCount.BudgetPilot
