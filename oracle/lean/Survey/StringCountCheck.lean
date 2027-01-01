import Survey.StringCount

/-! The hypotheses of `Survey.string_bins` hold for f = ½ + x and the radius n^(-1/2), and the axioms. Run with
`lake env lean oracle/lean/Survey/StringCountCheck.lean`. -/

open MeasureTheory Set Filter Survey
open scoped Topology

/-- The string of radius n^(-1/2) exists, and it has at least 1.32 bins per natural length. -/
example : ∃ (B : ∀ n, Sample n → Bins) (v : ∀ n, Sample n → ℝ × ℝ → ℝ),
    (∀ᶠ n : ℕ in atTop, ∀ᵐ X ∂samples line n, IsString X ((n:ℝ)^(-(1/2):ℝ)) (B n X) (v n X)) ∧
    Likely line fun n X => 1.32 * ((n:ℝ)^(1/3:ℝ) * ∫ x in (0:ℝ)..1, natural line x) ≤ (B n X).card := by
  classical
  have hr : Radius fun n => (n:ℝ)^(-(1/2):ℝ) := by
    refine ⟨?_, 1, .of_forall fun n => (one_mul _).ge⟩
    refine ((tendsto_rpow_atTop (show (0:ℝ) < 1/6 by norm_num)).comp tendsto_natCast_atTop_atTop).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    rw [Function.comp_apply, ← Real.rpow_add hn']
    norm_num
  have hm : Survey.PiecewiseMonotone line := by
    refine ⟨1, fun i => (i:ℝ), Nat.mono_cast, by simp, by simp, fun i _ => .inl ?_⟩
    intro x _ y _ h
    unfold line; linarith
  have he (n : ℕ) (X : Sample n) : ∃ p : Bins × (ℝ × ℝ → ℝ),
      (∃ B v, IsString X ((n:ℝ)^(-(1/2):ℝ)) B v) → IsString X ((n:ℝ)^(-(1/2):ℝ)) p.1 p.2 := by
    by_cases h : ∃ B v, IsString X ((n:ℝ)^(-(1/2):ℝ)) B v
    · obtain ⟨B, v, h⟩ := h; exact ⟨(B, v), fun _ => h⟩
    · exact ⟨(∅, 0), fun h' => absurd h' h⟩
  choose p hp using he
  have hs : ∀ᶠ n : ℕ in atTop, ∀ᵐ X ∂samples line n,
      IsString X ((n:ℝ)^(-(1/2):ℝ)) (p n X).1 (p n X).2 := by
    filter_upwards [(radius_iff.mp hr).enough, eventually_gt_atTop 0] with n h1 hn
    filter_upwards [samples_distinct line_density n] with X hX
    obtain ⟨B, v, h2, -⟩ := string_exists hn hX h1
    exact hp n X ⟨B, v, h2⟩
  obtain ⟨h1, h2⟩ := string_bins line_density hm hr hr (r := fun n _ => (n:ℝ)^(-(1/2):ℝ))
    (fun n => measurable_const) (.of_forall fun n => .of_forall fun X => ⟨le_rfl, le_rfl⟩) hs
  exact ⟨_, _, hs, h2 _ h1⟩

#print axioms string_bins
