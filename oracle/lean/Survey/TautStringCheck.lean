import Survey.TautString
import StringShare.Peak

/-! The hypotheses of `Survey.TautString` hold for f = ½ + x, and the axioms. Run with
`lake env lean oracle/lean/Survey/TautStringCheck.lean`. -/

open MeasureTheory Set Filter Survey
open scoped Topology

/-- Every multiple of n^(-1/2) satisfies the condition on the radius. -/
theorem root_radius {c : ℝ} (hc : 0 < c) : Radius fun n => c * (n:ℝ)^(-(1/2):ℝ) where
  large := by
    have h := ((tendsto_rpow_atTop (show (0:ℝ) < 1/6 by norm_num)).comp
      tendsto_natCast_atTop_atTop).const_mul_atTop hc
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    rw [Function.comp_apply, mul_left_comm, ← Real.rpow_add hn']
    norm_num
  small := ⟨c, .of_forall fun n => le_rfl⟩

theorem line_monotone : Survey.PiecewiseMonotone line := by
  refine ⟨1, fun i => (i:ℝ), Nat.mono_cast, by simp, by simp, fun i _ => .inl ?_⟩
  intro x _ y _ h
  unfold line; linarith

/-- The risk of the string of radius n^(-1/2) for ½ + x, and the comparison with the oracles. -/
example := (string_rule (root_radius one_pos)).choose_spec.2.2 line line_density line_monotone

/-- `string_risk` for a radius c(X) n^(-1/2), where the sample chooses c(X) between 0.151 and 1.137 in any
measurable way. The strings exist for almost every sample, if n is large. -/
example (c : ∀ n, Sample n → ℝ) (hc : ∀ n, Measurable (c n)) (h : ∀ n X, c n X ∈ Icc (0.151:ℝ) 1.137) :
    ∃ (B : ∀ n, Sample n → Bins) (v : ∀ n, Sample n → ℝ × ℝ → ℝ),
      (∀ᶠ n : ℕ in atTop, ∀ᵐ X ∂samples line n,
        IsString X (c n X * (n:ℝ)^(-(1/2):ℝ)) (B n X) (v n X)) ∧
      HasRisk line (fun n X => loss line (stringHist X (B n X) (v n X))) (G * J line) := by
  classical
  have hl := root_radius (show (0:ℝ) < 0.151 by norm_num)
  have hin (n : ℕ) (X : Sample n) :
      c n X * (n:ℝ)^(-(1/2):ℝ) ∈ Icc (0.151 * (n:ℝ)^(-(1/2):ℝ)) (1.137 * (n:ℝ)^(-(1/2):ℝ)) :=
    ⟨mul_le_mul_of_nonneg_right (h n X).1 (by positivity),
      mul_le_mul_of_nonneg_right (h n X).2 (by positivity)⟩
  have he (n : ℕ) (X : Sample n) : ∃ p : Bins × (ℝ × ℝ → ℝ),
      (∃ B v, IsString X (c n X * (n:ℝ)^(-(1/2):ℝ)) B v) →
        IsString X (c n X * (n:ℝ)^(-(1/2):ℝ)) p.1 p.2 := by
    by_cases h : ∃ B v, IsString X (c n X * (n:ℝ)^(-(1/2):ℝ)) B v
    · obtain ⟨B, v, h⟩ := h; exact ⟨(B, v), fun _ => h⟩
    · exact ⟨(∅, 0), fun h' => absurd h' h⟩
  choose p hp using he
  have hs : ∀ᶠ n : ℕ in atTop, ∀ᵐ X ∂samples line n,
      IsString X (c n X * (n:ℝ)^(-(1/2):ℝ)) (p n X).1 (p n X).2 := by
    filter_upwards [(radius_iff.mp hl).enough, eventually_gt_atTop 0] with n h1 hn
    filter_upwards [samples_distinct line_density n] with X hX
    obtain ⟨B, v, h2, -⟩ := string_exists (ε := c n X * (n:ℝ)^(-(1/2):ℝ)) hn hX
      (h1.trans (by linarith [(hin n X).1]))
    exact hp n X ⟨B, v, h2⟩
  exact ⟨fun n X => (p n X).1, fun n X => (p n X).2, hs,
    (string_risk line_density line_monotone hl (root_radius (by norm_num))
      (fun n => (hc n).mul_const _) (.of_forall fun n => ae_of_all _ (hin n)) hs).1.1⟩

example := local_bound line_density (by unfold line; fun_prop)
  (fun x hx => by unfold line; linarith [hx.1])

/-- A two-sided Brownian motion exists, so the first part of `string_constant` is about something. -/
example := string_constant.1 _ _ _ _ OracleCount.StringShare.right_brownian OracleCount.StringShare.left_brownian
  OracleCount.StringShare.sides_indep

/-- `string_convex` for the length and for the energy. -/
example {n : ℕ} {X : Sample n} {ε : ℝ} {B : Bins} {v : ℝ × ℝ → ℝ} (h : IsString X ε B v) :=
  And.intro (@string_convex _ _ _ _ _ h _ OracleCount.TautString.unitLen_convex)
    (@string_convex _ _ _ _ _ h _ (Even.strictConvexOn_pow even_two two_ne_zero))

/-- The two functions of the slope, written out. -/
example : OracleCount.TautString.unitLen = fun s => √(1 + s^2) := rfl

/-- One observation at 1/2 and radius 1/2. The diagonal is in the tube, so it is the shortest path. -/
example : InTube (fun _ : Fin 1 => (1/2:ℝ)) (1/2) id := by
  constructor <;> norm_num [upTo, below]
  · intro x h0 h1; split_ifs <;> linarith
  · intro x h0 h1; split_ifs <;> linarith

example := shortest_iff (X := fun _ : Fin 1 => (1/2:ℝ)) (ε := 1/2) one_pos
  ⟨Function.injective_of_subsingleton _, fun _ => by norm_num⟩ (by norm_num)

#print axioms string_exists
#print axioms string_shortest
#print axioms shortest_iff
#print axioms string_convex
#print axioms string_minimizes
#print axioms string_risk
#print axioms string_constant
#print axioms string_rule
#print axioms string_fails
#print axioms local_bound
