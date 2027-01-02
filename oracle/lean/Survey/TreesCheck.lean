import Survey.Trees

/-! The hypotheses of `Survey.Trees` hold for f = ½ + x, and the axioms. Run with
`lake env lean oracle/lean/Survey/TreesCheck.lean`. -/

open Set Filter Survey GrownTree
open scoped Topology

theorem line_smooth' : SmoothDensity Survey.line where
  smooth := by unfold Survey.line; fun_prop
  pos x hx := by unfold Survey.line; linarith [hx.1]
  mass := line_density.mass

theorem line_steep' (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : derivWithin Survey.line (Icc 0 1) x ≠ 0 := by
  have h : HasDerivAt Survey.line 1 x := by unfold Survey.line; exact (hasDerivAt_id x).const_add _
  rw [h.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one x hx)]
  exact one_ne_zero

/-- A least count of five and no least width: with probability tending to one no pruning has the usual rate. -/
example : ∃ c : ℝ, 0 < c ∧ ∀ p < 1, ∀ᶠ n : ℕ in atTop, LossGe Survey.line n
    (c * Real.log (Real.log (min ((n:ℝ)^(1/3:ℝ)) (1/((n:ℝ)^(1/3:ℝ) * max 0 ((5:ℕ)/(n:ℝ))))))^(2/3:ℝ) *
      (n:ℝ)^(-(2/3):ℝ)) p fun _ => PrunedCart (floorRule 0 5) := by
  obtain ⟨c, hc, H⟩ := small_floor line_smooth' line_notUniform
  refine ⟨c, hc, (H (fun n => max 0 ((5:ℕ)/(n:ℝ))) (fun _ _ => floorRule 0 5)
    (.of_forall fun n => .between 0 5 (by norm_num)) ?_).2⟩
  have h := ((tendsto_rpow_neg_atTop (show (0:ℝ) < 2/3 by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul 5
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have e : (n:ℝ)^(-(2/3):ℝ) = (n:ℝ)^(1/3:ℝ) * (n:ℝ)⁻¹ := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hn']; norm_num
  rw [max_eq_right (by positivity), Function.comp, e]
  push_cast; ring

/-- Cuts at every real number with least width n^(-1/3) have the usual rate, for either score. -/
example {s} (hs : IsScore s) : ∃ K : ℝ, ∀ᶠ n : ℕ in atTop, RiskLe Survey.line n (K * (n:ℝ)^(-(2/3):ℝ)) fun X =>
    BestCart Survey.line (s X) (realRule ((n:ℝ)^(-(1/3):ℝ))) := by
  refine (rate_iff line_smooth' line_notUniform hs (h := fun n => (n:ℝ)^(-(1/3):ℝ)) (A := fun n _ => realRule _)
    ?_ ?_).mpr ⟨1, 1, one_pos, .of_forall fun n => by simp⟩
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    exact .real _ (by positivity)
  · filter_upwards [eventually_gt_atTop 0] with n hn
    exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn) (by norm_num)

/-- Least squares with least width (n+1)^(-3/2). The order is at most 1 and is (n² w)^(-2/3), about n^(-1/3). -/
example := real_cuts line_smooth' line_steep' (show (0:ℝ) < 1/2 by norm_num)

example : Order (1/2) (fun _ => lsScore) (fun n : ℕ => ((n:ℝ)+1)^(-(3/2):ℝ))
    fun n => min 1 (1/(n^2*((n:ℝ)+1)^(-(3/2):ℝ)))^(2/3:ℝ) := by
  refine .tinySquares ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rw [show (-(1+1/2) : ℝ) = -(3/2) by norm_num]
  exact Real.rpow_le_rpow_of_nonpos hn' (by linarith) (by norm_num)

example := balanced_counts line_density line_smooth'.lower (η := 1/4) (by norm_num) (by norm_num)

example (n : ℕ) := balanced_exists (n := n) line_density (1/4)

#print axioms large_floor
#print axioms small_floor
#print axioms rate_iff
#print axioms real_cuts
#print axioms balanced_exists
#print axioms balanced_counts
