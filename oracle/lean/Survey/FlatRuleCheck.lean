import Survey.FlatRule
import TameRate.PowPlaces

/-! `Survey.flat_rule` for concrete densities, and the axioms. Run with
`lake env lean oracle/lean/Survey/FlatRuleCheck.lean`. -/

open Survey MeasureTheory Set Filter

/-- One rule, without a parameter to choose. The pole (4/5) x^(-1/5) is in the first part with p = 2/3, and there no
logarithm is left. At (3/5) x^(-2/5), where J is infinite, the rate is (log n / n)^(1/3). This pole is in the class with
α = 1/2, p = 10/9 and some L. On the whole class the rule has the exponent 1/3, up to a power of log n, and by
`Survey.class_bound` no estimator has a better one. -/
example : ∃ B : ∀ n, Sample n → Bins, IsRule B ∧ FlatRule 2500 100 B ∧
    RoughOf (2/3) (pole (1/5)) ∧ RateAt B (pole (1/5)) (fun n => (n:ℝ)^(-(2/3):ℝ)) ∧
    RateAt B (pole (2/5)) (fun n => (Real.log n / n)^(1/3:ℝ)) ∧
    ∃ L : ℝ, 0 < L ∧ StepClass (1/2) (10/9) L (pole (2/5)) ∧
      (∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∃ f, StepClass (1/2) (10/9) L f ∧
        ENNReal.ofReal (c * (n:ℝ)^(-(1/3):ℝ)) ≤
          ∫⁻ X, (∫⁻ x in Icc (0:ℝ) 1, ENNReal.ofReal ((hist X (B n X) x - f x)^2)) ∂samples f n) ∧
      ∃ C : ℝ, 0 < C ∧ ∃ k : ℕ, ∀ᶠ n : ℕ in atTop, ∀ f, StepClass (1/2) (10/9) L f →
        ∫⁻ X, (∫⁻ x in Icc (0:ℝ) 1, ENNReal.ofReal ((hist X (B n X) x - f x)^2)) ∂samples f n ≤
          ENNReal.ofReal (C * Real.log n ^ k * (n:ℝ)^(-(1/3):ℝ)) := by
  obtain ⟨B, h1, h2, hm, -, -, hu, -, hp⟩ := flat_rule.{0, 0}
  obtain ⟨L, hL, h⟩ := pole_in_class (β := 2/5) (α := 1/2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have e : (1:ℝ)/(1/2+2/5) = 10/9 := by norm_num
  have r : min (2*(1/2:ℝ)/(2*(1/2)+1)) ((1-2*(2/5))/(1-2/5)) = 1/3 := by norm_num
  rw [e] at h
  have up := hu (1/2) (10/9) L (2/5) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hL (by norm_num)
    (by norm_num) (by norm_num)
  obtain ⟨c, hc, lo⟩ := class_bound (α := 1/2) (p := 10/9) (b := 2/5) (by norm_num) (by norm_num) (by norm_num) hL
    (by norm_num) (by norm_num) (by norm_num)
  rw [r] at up lo
  refine ⟨B, h1, h2, pole_two_thirds (by norm_num) (by norm_num),
    (hp _ (by norm_num) (by norm_num)).1 (by norm_num), ?_, L, hL, h, ⟨c, hc, lo.mono fun n hn => hn _ (hm n)⟩, up⟩
  have := (hp (2/5) (by norm_num) (by norm_num)).2.2 (by norm_num)
  norm_num at this ⊢
  exact this

/-- At (3/5) x^(-2/5) the floor costs at most a factor (log n)^(2/3) against Mₙ. No o-minimal structure is used. -/
example : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
    unseen (pole (2/5)) (Real.log n / n) ≤ C * Real.log n ^ (2/3:ℝ) * M (pole (2/5)) n := by
  have h0 : (0:ℝ) < 2/5 := by norm_num
  have h1 : (2/5:ℝ) < 1/2 := by norm_num
  refine OracleCount.PrunedTree.FloorTame.peak_log (OracleCount.TameRisk.Shape.pow_dens h1)
    (OracleCount.TameRate.places_pow h0 h1) ?_
  have := OracleCount.TameRate.M_one_pos (OracleCount.TameRisk.Infinite.cut_sDens (OracleCount.TameRisk.Shape.pow_dens h1))
    (OracleCount.TameRate.pieces_cut (OracleCount.TameRisk.Shape.pow_pieces h0))
    fun h => OracleCount.TameRate.pow_not_const h0 h1 (OracleCount.TameRate.const_cut h)
  rwa [OracleCount.TameRate.M_cut] at this

#print axioms Survey.flat_rule
#print axioms Survey.unseen_le_M
#print axioms OracleCount.PrunedTree.Flat.class_flat
#print axioms OracleCount.PrunedTree.Flat.light_level
#print axioms OracleCount.PrunedTree.FloorTame.peak_cost
