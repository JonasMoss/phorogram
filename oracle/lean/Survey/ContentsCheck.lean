import Survey.Contents

/-! The hypotheses of `Survey.Contents` hold for f = ½ + x, and the axioms. Run with
`lake env lean oracle/lean/Survey/ContentsCheck.lean`. -/

open MeasureTheory Set Filter Survey
open scoped Topology

private theorem tol (a : ℝ) (ha : a < 3) : Tendsto (fun n : ℕ => (n:ℝ)^a * ((n:ℝ)+1)^(-3:ℝ)) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => (n:ℝ)^(-(3-a))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
  refine squeeze_zero' (.of_forall fun n => by positivity) ?_ h
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rw [show -(3-a) = a + -3 by ring, Real.rpow_add hn']
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hn' (by linarith : (n:ℝ) ≤ n+1) (by norm_num))
    (by positivity)

/-- There are partitions as in the theorem, for every sequence of observations. -/
example (ω : ℕ → ℝ) : ∃ B : ℕ → Bins, ∀ n, Within line (first n ω) (((n:ℝ)+1)^(-3:ℝ)) (B n) :=
  ⟨_, fun n => (exists_within line (first n ω) (by positivity)).choose_spec⟩

example : ∀ᵐ ω ∂sequences line, ∀ B : ℕ → Bins,
    (∀ᶠ n in atTop, Within line (first n ω) (((n:ℝ)+1)^(-3:ℝ)) (B n)) →
      Tendsto (fun n : ℕ => (occupied (first n ω) (B n) : ℝ) / (n:ℝ)^(2/3:ℝ)) atTop
        (𝓝 (κ * ∫ x in (0:ℝ)..1, (line x * |deriv line x|)^(1/3:ℝ))) :=
  (number_and_contents line_density (tol (7/3) (by norm_num))).mono fun _ h B hB => (h B hB).1

example : ∀ᵐ ω ∂sequences line, ∀ B : ℕ → Bins,
    (∀ᶠ n in atTop, Within line (first n ω) (((n:ℝ)+1)^(-3:ℝ)) (B n)) →
      Tendsto (fun n => ∑' k : ℕ, |(withCount (first n ω) (B n) (k+1) : ℝ) / occupied (first n ω) (B n) -
        Real.exp (-(k+1)) * (k+1:ℝ)^k / (k+1).factorial|) atTop (𝓝 0) :=
  (number_and_contents line_density (tol (7/3) (by norm_num))).mono fun _ h B hB => (h B hB).2 line_notUniform

example : ∃ c : ℝ, 0 < c ∧ ∀ δ : ℝ, 0 < δ → ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop,
    samples line n {X | ¬ (c * min ((n/((n:ℝ)+1)^(-3:ℝ))^(1/5:ℝ)) ((n:ℝ)^(2/3:ℝ)) ≤
      binsWithin line X (((n:ℝ)+1)^(-3:ℝ)) ∧ binsWithin line X (((n:ℝ)+1)^(-3:ℝ)) ≤
        K * min ((n/((n:ℝ)+1)^(-3:ℝ))^(1/5:ℝ)) ((n:ℝ)^(2/3:ℝ)))} ≤ ENNReal.ofReal δ := by
  obtain ⟨c, hc, h⟩ := few_suffice line_density (fun x hx => by unfold line; linarith [hx.1]) line_notUniform
  refine ⟨c, hc, fun δ hδ => ?_⟩
  obtain ⟨K, hK, h⟩ := h δ hδ
  exact ⟨K, hK, h (fun n => ((n:ℝ)+1)^(-3:ℝ)) (fun n => by positivity) (tol (2/3) (by norm_num))⟩

#print axioms number_and_contents
#print axioms few_suffice
