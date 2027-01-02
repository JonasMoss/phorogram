import Survey.LogNeeded
import Survey.FlatRule

/-! The upper bound of `Survey.flat_rule` and the lower bound of `Survey.log_needed` side by side, and the axioms. Run
with `lake env lean oracle/lean/Survey/LogNeededCheck.lean`. -/

open Survey MeasureTheory Set Filter

/-- **The minimax rate for p = 2/3 is (log n / n)^(2/3).** One rule B has it on the densities with f ≤ M and
V_(2/3)(f²) ≤ v, for all M > 1 and v > 0. No estimator has a better one there, so B has no better one either. -/
example : ∃ B : ∀ n, Sample n → Bins, IsRule B ∧ FlatRule 2500 100 B ∧ ∀ M > 1, ∀ v > 0,
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      (∀ f, RoughOf (2/3) f → (∀ x, f x ≤ M) → (roughness (2/3) fun x => f x ^ 2) ≤ v →
        ∫ X, loss f (hist X (B n X)) ∂samples f n ≤ C * (Real.log n / n)^(2/3:ℝ)) ∧
      (∀ h : Sample n → ℝ → ℝ, Measurable (Function.uncurry h) →
        ∃ f, RoughOf (2/3) f ∧ (∀ x, f x ≤ M) ∧ (roughness (2/3) fun x => f x ^ 2) ≤ v ∧
          ENNReal.ofReal (c * (Real.log n / n)^(2/3:ℝ)) ≤
            ∫⁻ X, (∫⁻ x in Icc (0:ℝ) 1, ENNReal.ofReal ((h X x - f x)^2)) ∂samples f n) ∧
      ∃ f, RoughOf (2/3) f ∧ (∀ x, f x ≤ M) ∧ (roughness (2/3) fun x => f x ^ 2) ≤ v ∧
        c * (Real.log n / n)^(2/3:ℝ) ≤ ∫ X, loss f (hist X (B n X)) ∂samples f n := by
  obtain ⟨B, h1, h2, hm, h4, up, -⟩ := flat_rule.{0, 0}
  refine ⟨B, h1, h2, fun M hM v hv => ?_⟩
  obtain ⟨C, hC, up⟩ := up (2/3) le_rfl v hv
  obtain ⟨c, hc, lo⟩ := log_needed hM hv
  refine ⟨c, C, hc, hC, ?_⟩
  filter_upwards [lo, eventually_ge_atTop 2] with n lo hn
  refine ⟨fun f hf _ hv => up f hf hv n hn, fun h hh => ?_, ?_⟩
  · obtain ⟨f, a1, a2, a3, -, -, a4⟩ := lo h hh
    exact ⟨f, a1, a2, a3, a4⟩
  · obtain ⟨f, a1, a2, a3, -, -, a4⟩ := lo _ (hm n)
    have hs : MemLp f 2 (volume.restrict (Icc 0 1)) := by rw [unit_eq]; exact a1.qdens.memLp
    rw [risk_lintegral hs (h4 f (fun x _ => a1.nonneg x) a1.mass hs n hn).1] at a4
    exact ⟨f, a1, a2, a3, (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun X =>
      intervalIntegral.integral_nonneg_of_forall zero_le_one fun _ => sq_nonneg _)).mp a4⟩

/-- The class is not empty: M = 2, v = 1. -/
example : ∃ f, RoughOf (2/3) f ∧ (∀ x, f x ≤ 2) ∧ (roughness (2/3) fun x => f x ^ 2) ≤ 1 := by
  obtain ⟨c, -, h⟩ := log_needed (M := 2) (v := 1) (by norm_num) (by norm_num)
  obtain ⟨n, h⟩ := h.exists
  obtain ⟨f, a1, a2, a3, -⟩ := h (fun _ _ => 0) measurable_const
  exact ⟨f, a1, a2, a3⟩

#print axioms Survey.log_needed
