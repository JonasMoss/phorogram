import StringLines.Mean
import StringLines.Zeros
import Mathlib.Tactic

/-! Audit of the bound for the mean number of faces of a convex minorant, with an example,
and of the histograms fitted to straight lines through averages of the taut string. Run with
`lake env lean oracle/lean/StringLinesCheck.lean`. The first example is the uniform density, the second
the density 6x(1-x), which has a peak and is zero at both ends. -/

open MeasureTheory Set Filter
open OracleCount.StringSlope OracleCount.StringLines OracleCount.GeneralPilot OracleCount.TautString
open OracleCount.SharpRisk OracleCount
open scoped ENNReal Topology
noncomputable section

#print axioms face_count
#print axioms face_region

/-- Five uniform observations, all in [0,1], and the faces with a mean gap between 1/10 and 1/5. -/
example : ∫⁻ y in region 5 (Icc 0 1) 0 4, sampleFaces 1 (Ioo (1/10) (1/5)) 0 4 y *
      ∏ l, (Icc (0:ℝ) 1).indicator 1 (y l) ≤
    ∑ j ∈ Finset.Icc 1 (labels 5 0 4).length, ENNReal.ofReal (1/j) *
      ∫⁻ y in region 5 (Icc 0 1) 0 4 ∩ {y | FirstGaps 1 (Ioo (1/10) (1/5)) 0 4 j y},
        ∏ l, (Icc (0:ℝ) 1).indicator 1 (y l) := by
  have hR : MeasurableSet (region 5 (Icc (0:ℝ) 1) 0 4) := by
    have e : region 5 (Icc (0:ℝ) 1) 0 4 = (⋂ i : Fin 5, ⋂ j : Fin 5, ⋂ _ : i < j, {y | y i < y j}) ∩
        ⋂ l : Fin 5, {y | y l ∈ Icc (0:ℝ) 1 ↔ 0 ≤ l.val ∧ l.val ≤ 4} := by
      ext y; simp only [region, StrictMono, mem_ofPred_eq, mem_inter_iff, mem_iInter]
    rw [e]
    exact (MeasurableSet.iInter fun i => .iInter fun j => .iInter fun _ =>
      measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j)).inter
      (.iInter fun l => (measurable_pi_apply l measurableSet_Icc).iff (.const _))
  exact face_region one_ne_zero measurableSet_Ioo
    (measurable_one.indicator measurableSet_Icc) (c := 1)
    (fun x hx => by rw [indicator_of_mem hx]; rfl) 0 4 hR

#print axioms lines_rule
#print axioms lines_risk
#print axioms block_near
#print axioms avg_err
#print axioms finite_zeros

/-- The rule with r = 1/2, k = n^{1/10}, rounded up, and lam = n^{-9/40}. It does not know the
density. -/
theorem tenth_lines : ∃ (g : ∀ n : ℕ, (Fin n → ℝ) → ℝ → ℝ) (B : ∀ n : ℕ, (Fin n → ℝ) → Bins),
    (∀ n, L2Pilot (g n)) ∧ (∀ n, CountableRule (B n)) ∧
    (∀ᶠ n : ℕ in atTop, ∀ X : Fin n → ℝ, TautString.Good X →
      IsLines X (1/2/√n) (tenth n) (reach n) (g n X)) ∧
    (∀ n X, PilotNear (g n X) X (B n X) (1/((n:ℝ)+1))) ∧
    ∀ (f : ℝ → ℝ) (Z : Finset ℝ) (H : ℝ), H1Density f → PiecewiseMonotone f →
      PieceSmooth f Z H → (∀ᵐ x ∂unitVol, deriv f x ≠ 0) →
      (∀ᶠ n : ℕ in atTop, Integrable (fun X => histLoss f X (B n X)) (sampleLaw f n)) ∧
      Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, histLoss f X (B n X) ∂sampleLaw f n) atTop
        (𝓝 (sharpC * ∫ x in (0:ℝ)..1, (f x * |deriv f x|)^(2/3:ℝ))) := by
  refine lines_rule (by norm_num) tenth_window (fun n => by positivity) ?_
  have h1 : Tendsto (fun n : ℕ => (n:ℝ)^(-(1/3):ℝ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  refine squeeze_zero' (.of_forall fun n => by positivity) ?_ h1
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  rw [← rate_split hn, div_eq_mul_one_div ((n:ℝ)^(2/3:ℝ)) (n:ℝ)]
  gcongr; linarith

#print axioms tenth_lines

theorem peak_deriv (x : ℝ) : HasDerivAt (fun x : ℝ => 6*x*(1-x)) (6-12*x) x := by
  have := ((hasDerivAt_id' x).const_mul 6).mul ((hasDerivAt_id' x).const_sub 1)
  exact this.congr_deriv (by ring)

theorem peak_eq : deriv (fun x : ℝ => 6*x*(1-x)) = fun x => 6-12*x :=
  funext fun x => (peak_deriv x).deriv

/-- The density 6x(1-x) on [0,1]. -/
theorem peak_h1 : H1Density (fun x : ℝ => 6*x*(1-x)) := by
  refine ⟨?_, ?_, fun x hx => ?_, ?_⟩
  · refine LipschitzOnWith.absolutelyContinuousOnInterval (K := 6) ?_
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    rw [uIcc_of_le zero_le_one] at hx hy
    rw [Real.dist_eq, Real.dist_eq, show 6*x*(1-x) - 6*y*(1-y) = 6*(1-x-y)*(x-y) by ring, abs_mul]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    rw [NNReal.coe_ofNat, abs_le]
    constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
  · rw [peak_eq]; exact (by fun_prop : Continuous fun x : ℝ => (6-12*x)^2).intervalIntegrable _ _
  · exact mul_nonneg (by linarith [hx.1]) (by linarith [hx.2])
  · rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => 3*x^2-2*x^3)
      (fun x _ => (((hasDerivAt_pow 2 x).const_mul 3).sub ((hasDerivAt_pow 3 x).const_mul 2)).congr_deriv
        (by norm_num; ring)) ((by fun_prop : Continuous fun x : ℝ => 6*x*(1-x)).intervalIntegrable _ _)]
    norm_num

theorem peak_smooth : PieceSmooth (fun x : ℝ => 6*x*(1-x)) ∅ 12 where
  H0 := by norm_num
  bdd x hx _ := ⟨(peak_deriv x).differentiableAt, by
    rw [peak_eq]; exact abs_le.mpr ⟨by linarith [hx.2], by linarith [hx.1]⟩⟩
  lip x _ y _ _ := by
    rw [peak_eq]; simp only
    rw [show 6-12*x-(6-12*y) = 12*(y-x) by ring, abs_mul, abs_sub_comm y]; norm_num

/-- The density 6x(1-x) meets all hypotheses. The limit is sharpC ∫ (6x(1-x) |6-12x|)^{2/3} dx. -/
theorem peak_example : ∃ B : ∀ n : ℕ, (Fin n → ℝ) → Bins, (∀ n X, FreePartition (B n X)) ∧
    Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) *
      ∫ X, histLoss (fun x => 6*x*(1-x)) X (B n X) ∂sampleLaw (fun x => 6*x*(1-x)) n) atTop
        (𝓝 (sharpC * ∫ x in (0:ℝ)..1, (6*x*(1-x) * |6-12*x|)^(2/3:ℝ))) := by
  obtain ⟨g, B, -, -, -, hB, h⟩ := tenth_lines
  have hz := finite_zeros (F := {1/2}) peak_h1 peak_smooth fun x _ _ hx => by
    rw [peak_eq]; intro h0
    exact hx (Finset.mem_singleton.mpr (by linarith))
  refine ⟨B, fun n X => (hB n X).1, ?_⟩
  have h1 := (h _ ∅ 12 peak_h1 hz.1 peak_smooth hz.2).2
  simpa only [peak_eq] using h1

#print axioms peak_example
