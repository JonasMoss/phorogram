import StringLines.Mean
import StringLines.Risk
import Mathlib.Tactic

/-! Audit of the bound for the mean number of faces of a convex minorant, with an example,
and of the histograms fitted to straight lines through averages of the taut string. Run with
`lake env lean oracle/lean/StringLinesCheck.lean`. The first example is the uniform density, the second
the density 2x. -/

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
#print axioms good_bound
#print axioms all_turns

/-- The density 2x on [0,1]. It is zero at 0. -/
theorem line_h1 : H1Density (fun x : ℝ => 2*x) := by
    funext x; have h := (hasDerivAt_id x).const_mul 2; rw [mul_one] at h; exact h.deriv
    funext x; simp ((hasDerivAt_id x).const_mul 2).deriv
  refine ⟨?_, by rw [hd]; exact intervalIntegrable_const, fun x hx => by linarith [hx.1], ?_⟩
  · exact (LipschitzWith.of_dist_le_mul (K := 2) fun x y => by
      rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul]; norm_num).lipschitzOnWith
        |>.absolutelyContinuousOnInterval
  · rw [intervalIntegral.integral_const_mul, integral_id]; norm_num

/-- The rule with r = 1/2 and k = n^{1/10}, rounded up. It does not know the density. -/
theorem tenth_lines : ∃ (g : ∀ n : ℕ, (Fin n → ℝ) → ℝ → ℝ) (B : ∀ n : ℕ, (Fin n → ℝ) → Bins),
    (∀ n, L2Pilot (g n)) ∧ (∀ n, CountableRule (B n)) ∧
    (∀ᶠ n : ℕ in atTop, ∀ X : Fin n → ℝ, TautString.Good X → ∃ S m t w,
      Taut (upCdf X) (loCdf X) S (1/2/√n) m t w ∧ g n X = pilotLines n m (tenth n) t w) ∧
    (∀ n X, PilotNear (g n X) X (B n X) (1/((n:ℝ)+1))) ∧
    ∀ (f d : ℝ → ℝ) (H : ℝ), H1Density f →
      (∀ x ∈ Icc (0:ℝ) 1, HasDerivWithinAt f (d x) (Icc 0 1) x) →
      (∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, |d x - d y| ≤ H * |x-y|) →
      (∀ x ∈ Icc (0:ℝ) 1, d x ≠ 0) →
      (∀ᶠ n : ℕ in atTop, Integrable (fun X => histLoss f X (B n X)) (sampleLaw f n)) ∧
      Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, histLoss f X (B n X) ∂sampleLaw f n) atTop
        (𝓝 (sharpC * ∫ x in (0:ℝ)..1, (f x * |deriv f x|)^(2/3:ℝ))) := by
  refine lines_rule (by norm_num) tenth_ok.1 tenth_ok.2 (fun n => by positivity) ?_
  have h1 : Tendsto (fun n : ℕ => (n:ℝ)^(-(1/3):ℝ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  refine squeeze_zero' (.of_forall fun n => by positivity) ?_ h1
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  rw [← rate_split hn, div_eq_mul_one_div ((n:ℝ)^(2/3:ℝ)) (n:ℝ)]
  gcongr; linarith

#print axioms tenth_lines

/-- The density 2x meets all hypotheses. The limit is sharpC (∫ (4x)^{2/3} dx). -/
example : ∃ B : ∀ n : ℕ, (Fin n → ℝ) → Bins, (∀ n X, FreePartition (B n X)) ∧
    Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) *
      ∫ X, histLoss (fun x => 2*x) X (B n X) ∂sampleLaw (fun x => 2*x) n) atTop
        (𝓝 (sharpC * ∫ x in (0:ℝ)..1, (2*x * |2|)^(2/3:ℝ))) := by
  obtain ⟨g, B, -, -, -, hB, h⟩ := tenth_lines
  have hd (x : ℝ) : HasDerivAt (fun x : ℝ => 2*x) 2 x := by
    simpa using (hasDerivAt_id x).const_mul 2
  refine ⟨B, fun n X => (hB n X).1, ?_⟩
  have h1 := (h (fun x => 2*x) (fun _ => 2) 0 line_h1 (fun x _ => (hd x).hasDerivWithinAt)
    (by simp) (by simp)).2
  simpa only [(hd _).deriv] using h1
