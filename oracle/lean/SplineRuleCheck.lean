import SplineRule

/-! Audit of the spline rules. Run with `lake env lean oracle/lean/SplineRuleCheck.lean`. -/

open MeasureTheory Set Polynomial Filter SplineRule
open scoped Nat Finset Topology

#print axioms FitSpace.exists_represents
#print axioms FitSpace.pieces
#print axioms FitSpace.smooth
#print axioms isFit_fit
#print axioms isProj_proj
#print axioms Represents.unique
#print axioms close_to_pilot
#print axioms rule_loss
#print axioms rule_separate
#print axioms rule_smooth
#print axioms exists_closest
#print axioms implied_abstract
#print axioms implied_pilot
#print axioms converse_fails
#print axioms score_eq
#print axioms exists_least_score
#print axioms IsSplineSpace.pieces
#print axioms IsSplineSpace.smooth
#print axioms gap_eq
#print axioms gap_one
#print axioms gap_integral
#print axioms gap_deriv
#print axioms gap_zeros
#print axioms loss_eq_crit
#print axioms closest_iff_crit
#print axioms closest_add_poly
#print axioms ContDiff.hs
#print axioms hs_one
#print axioms oneStep_abstract
#print axioms noise_represents
#print axioms oneStep_sub
#print axioms oneStep_loss
#print axioms exists_close
#print axioms oneStep_bound
#print axioms point_le
#print axioms pieces_le
#print axioms exists_basis
#print axioms rest_sq
#print axioms noise_mean
#print axioms oneStep_mean
#print axioms exists_cells
#print axioms oneStep_rate
#print axioms integral_parts
#print axioms poly_far
#print axioms exists_near
#print axioms merge_crit
#print axioms flat_far
#print axioms flat_loss
#print axioms power_density
#print axioms flat_error
#print axioms limit_needed
#print axioms window_bound
#print axioms window_mean
#print axioms exists_point
#print axioms oracle_lower
#print axioms separate_lower
#print axioms smooth_lower
#print axioms oneStep_beats
#print axioms exists_spline
#print axioms equal_mean
#print axioms equal_upper
#print axioms separate_order
#print axioms smooth_order
#print axioms fit_tendsto
#print axioms smooth_span
#print axioms cluster_tendsto
#print axioms smooth_copies
#print axioms smooth_best_le

noncomputable section
variable {n s : ℕ} {X : Fin n → ℝ}

/-! ## The definitions -/

example (Z : Finset ℝ) (v : ℝ → ℝ) : v ∈ pieces s Z ↔ ∃ p : ℕ → ℝ[X],
    (∀ k, p k ∈ degreeLT ℝ s) ∧ ∀ x, v x = (p #{z ∈ Z | z ≤ x}).eval x := Iff.rfl

example (Z : Finset ℝ) (v : ℝ → ℝ) :
    v ∈ smooth s Z ↔ v ∈ pieces s Z ∧ ∀ k : ℕ, k + 2 ≤ s → ContDiff ℝ k v := Iff.rfl

/-- The fit by constants without a cut is the uniform density. -/
example (hn : 0 < n) : IsFit (pieces 1 ∅) X fun _ => 1 := by
  refine ⟨⟨fun _ => 1, fun _ => mem_degreeLT.mpr (by simp), fun x => by simp⟩, ?_⟩
  rintro v ⟨p, hp, hv⟩
  have h1 : v = fun _ => (p 0).coeff 0 := by
    funext x
    have h2 : p 0 = C ((p 0).coeff 0) := eq_C_of_degree_le_zero
      (Nat.WithBot.lt_one_iff_le_zero.mp (by simpa using mem_degreeLT.mp (hp 0)))
    rw [hv x, Finset.filter_empty, Finset.card_empty, h2]
    simp
  have : (n:ℝ) ≠ 0 := by positivity
  rw [h1]; simp [pair, mean, this]

/-! ## Proposition 1, with a closest space that exists -/

example {f g : ℝ → ℝ} (hf : Square f) (hg : Square g) (hn : 0 < n) (hX : ∀ i, X i ∈ Ico (0:ℝ) 1) :
    ∃ Z : Finset ℝ, IsFit (pieces s Z) X (fit (pieces s Z) X) ∧
      √(∫ x in (0:ℝ)..1, (fit (pieces s Z) X x - f x) ^ 2) ≤
        √(⨅ V : separateSpaces s, ∫ x in (0:ℝ)..1, (fit V X x - f x) ^ 2) +
          2 * √(∫ x in (0:ℝ)..1, (g x - f x) ^ 2) + 1 / √n := by
  obtain ⟨V, hV⟩ := exists_closest (separate_nonempty (s := s)) g X (τ := 1 / n) (by positivity)
  have h := rule_separate hf hg hV
  obtain ⟨Z, -, rfl⟩ := hV.1
  exact ⟨Z, isFit_fit (.pieces s Z) hX, h⟩

/-! ## Proposition 7, for a class of two spaces -/

example (hX : ∀ i, X i ∈ Ico (0:ℝ) 1) : ∃ V ∈ ({pieces 2 {1/2}, pieces 2 {1/3}} : Set (Submodule ℝ Fun)),
    IsFit V X (fit V X) ∧ Closest {pieces 2 {1/2}, pieces 2 {1/3}} ((1 + 1/5 : ℝ) • proj (pieces 3 ∅) (fit V X)) X V 0 := by
  obtain ⟨V, hV, h⟩ := exists_least_score (𝒱 := {pieces 2 {1/2}, pieces 2 {1/3}}) (by simp) (by simp)
    (pieces 3 ∅) (1/5) X
  have h𝒱 : ∀ V ∈ ({pieces 2 {1/2}, pieces 2 {1/3}} : Set (Submodule ℝ Fun)), FitSpace V := by
    rintro V (rfl | rfl) <;> exact .pieces 2 _
  exact ⟨V, hV, isFit_fit (h𝒱 V hV) hX, implied_pilot h𝒱 (.pieces 3 ∅) (by norm_num) hV h⟩

/-! ## Lemma 1 for lines, written out -/

/-- F_n - h dx, integrated twice. -/
def G (X : Fin n → ℝ) (h : ℝ → ℝ) (x : ℝ) : ℝ :=
  (∑ i, if X i < x then x - X i else 0) / n - ∫ y in (0:ℝ)..x, (x - y) * h y

theorem G_eq {h : ℝ → ℝ} (hh : Square h) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : gap 2 X h x = G X h x := by
  simp [gap_eq X hh hx, G]

/-- Separate lines, or continuous lines, and a pilot with two continuous derivatives. -/
example {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) (hX : ∀ i, X i ∈ Ico (0:ℝ) 1) (Z : Finset ℝ)
    {V : Submodule ℝ (ℝ → ℝ)} (hV : V = pieces 2 Z ∨ V = smooth 2 Z) {h : ℝ → ℝ} (hh : IsFit V X h) :
    ∫ x in (0:ℝ)..1, (h x - g x) ^ 2 =
      (∫ x in (0:ℝ)..1, h x * h x) + 2 * (∫ x in (0:ℝ)..1, G X h x * deriv (deriv g) x) +
        ((∫ x in (0:ℝ)..1, g x * g x) - 2 * ((∑ i, g (X i)) / n)) := by
  have hS : IsSplineSpace 2 Z V := by
    rcases hV with rfl | rfl
    · exact .pieces one_le_two Z
    · exact .smooth one_le_two Z
  have h1 := loss_eq_crit one_le_two hS (fun i => Ico_subset_Icc_self (hX i)) hh (hg.hs one_le_two)
  have h2 : pair (gap 2 X h) (iteratedDeriv 2 g) = ∫ x in (0:ℝ)..1, G X h x * deriv (deriv g) x := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le zero_le_one] at hx
    simp only [G_eq (hS.fitSpace.square h hh.mem) hx, iteratedDeriv_succ, iteratedDeriv_zero]
  rw [crit, h2] at h1
  simpa [loss, pair, mean] using h1

/-- The density 1/2 + x is in every H^s. -/
example (hs : 1 ≤ s) : Hs s fun x => 1/2 + x := ContDiff.hs hs (by fun_prop)

/-! ## Proposition 6 for the density 1/2 + x, the pilot 3x²/2 + x/2 and lines on four cells -/

example (hX : ∀ i, X i ∈ Ico (0:ℝ) 1) :
    loss (fun x => 1/2 + x) (oneStep (pieces 2 (equalCuts 4)) X fun x => 3/2 * x^2 + 1/2 * x) ≤
      (1 / (4:ℕ)) ^ (2 * 2) *
        loss (iteratedDeriv 2 fun x => 1/2 + x) (iteratedDeriv 2 fun x => 3/2 * x^2 + 1/2 * x) +
      pair (noise (pieces 2 (equalCuts 4)) X fun x => 1/2 + x)
        (noise (pieces 2 (equalCuts 4)) X fun x => 1/2 + x) :=
  oneStep_bound one_le_two (by norm_num) hX (ContDiff.hs one_le_two (by fun_prop))
    (ContDiff.hs one_le_two (by fun_prop))

/-! ## Proposition 6 for the density 1/2 + x and a pilot made from the sample

The mean of the density is 7/12. The pilot for `s = 1` is the line with slope 12(X̄ - 1/2), where X̄ is the sample
mean. This slope has mean 1 and variance at most 144/n. -/

theorem line_density : Density fun x => 1/2 + x where
  nonneg x hx := by linarith [hx.1]
  mass := by
    rw [intervalIntegral.integral_add (by simp) (by simp)]; simp; norm_num

theorem line_pilot : Tendsto (fun n => ∫⁻ X, ENNReal.ofReal (loss (iteratedDeriv 1 fun x => 1/2 + x)
    (iteratedDeriv 1 fun x => 12 * (mean X id - 1/2) * x)) ∂sampling (fun x => 1/2 + x) n) atTop (𝓝 0) := by
  have hsq : Square fun x : ℝ => 1/2 + x := (by fun_prop : Continuous fun x : ℝ => 1/2 + x).continuousOn.square
  have := law_prob line_density hsq
  have h12 : pair (fun x => 1/2 + x) id = 7/12 := by
    have e : ∀ x : ℝ, (1/2 + x) * id x = 1/2 * x + x ^ 2 := fun x => by simp; ring
    simp only [pair, e]
    rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul, integral_id,
      integral_pow]
    norm_num
  have hl (n : ℕ) (X : Fin n → ℝ) : loss (iteratedDeriv 1 fun x => 1/2 + x)
      (iteratedDeriv 1 fun x => 12 * (mean X id - 1/2) * x) = 144 * rest X (fun x => 1/2 + x) id ^ 2 := by
    have d1 : iteratedDeriv 1 (fun x : ℝ => 1/2 + x) = fun _ => 1 := by
      rw [iteratedDeriv_one]; funext x; simp
    have d2 : iteratedDeriv 1 (fun x : ℝ => 12 * (mean X id - 1/2) * x) = fun _ => 12 * (mean X id - 1/2) := by
      rw [iteratedDeriv_one]; funext x; simp
    rw [d1, d2, rest, h12]; simp [loss]; ring
  have hm : MemLp (id : ℝ → ℝ) 2 (law fun x => 1/2 + x) := by
    refine MemLp.of_bound measurable_id.aestronglyMeasurable 1 ?_
    filter_upwards [law_ae _] with x hx
    rw [id, Real.norm_eq_abs, abs_le]; constructor <;> linarith [hx.1, hx.2]
  set M := ∫ x, (id x : ℝ) ^ 2 ∂law fun x => 1/2 + x
  have h0 : Tendsto (fun n : ℕ => ENNReal.ofReal (144 * (M / n))) atTop (𝓝 0) := by
    have := ENNReal.tendsto_ofReal ((tendsto_const_div_atTop_nhds_zero_nat M).const_mul 144)
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0 (.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  obtain ⟨h1, h2⟩ := rest_sq line_density hsq hn hm
  simp only [hl]
  rw [← ofReal_integral_eq_lintegral_ofReal (h1.const_mul 144) (.of_forall fun _ => by positivity),
    integral_const_mul]
  gcongr

example : ∃ K : ℕ → ℕ, (∀ n, 0 < K n) ∧ Tendsto (fun n : ℕ =>
    ENNReal.ofReal ((n:ℝ) ^ (2 * (1:ℕ) / (2 * (1:ℕ) + 1) : ℝ)) * ∫⁻ X, ENNReal.ofReal (loss (fun x => 1/2 + x)
      (oneStep (pieces 1 (equalCuts (K n))) X fun x => 12 * (mean X id - 1/2) * x))
        ∂sampling (fun x => 1/2 + x) n) atTop (𝓝 0) :=
  oneStep_rate le_rfl line_density (ContDiff.hs le_rfl (by fun_prop))
    (fun _ _ _ => ContDiff.hs le_rfl (by fun_prop)) line_pilot

/-! ## A limit on the cells is needed, for separate lines and the density 3x² -/

/-- Near minimizers exist for the wrong derivatives that are used. -/
example (hX : ∀ i, X i ∈ Ico (0:ℝ) 1) (a η : ℝ) {τ : ℝ} (hτ : 0 < τ) : ∃ V, Near s (flat a η) X V τ :=
  exists_near hX (flat_square a η) hτ

/-- The second derivative of 3x² is 6. Let `d` be 0 up to η and 6 after. All near minimizers, at every sample, have
loss at least η⁵/1280 - τ. -/
example (hX : ∀ i, X i ∈ Ico (0:ℝ) 1) {η τ : ℝ} (hη : 0 ≤ η) (hη1 : η ≤ 1) {V : Submodule ℝ Fun}
    (hV : Near 2 (fun x => if x < η then 0 else 6) X V τ) :
    η ^ 5 / 1280 - τ ≤ ∫ x in (0:ℝ)..1, (fit V X x - 3 * x ^ 2) ^ 2 := by
  have h := flat_loss one_le_two hX (P := C 3 * Polynomial.X ^ 2) (natDegree_C_mul_X_pow_le _ _) hη hη1
    (fun x hx => by simp [hx.2]) hV
  rw [polyConst_two, coeff_C_mul, coeff_X_pow_self] at h
  simp only [loss, eval_mul, eval_C, eval_pow, eval_X] at h
  refine le_trans (le_of_eq ?_) h
  norm_num [Nat.factorial]; ring

/-! ## No spline beats the rate, for the densities 1/2 + x and 3x² -/

theorem line_not_const : ¬ ∃ p ∈ degreeLT ℝ 1, ∀ x ∈ Icc (0:ℝ) 1, 1/2 + x = p.eval x := by
  rintro ⟨p, hp, h⟩
  have hc := eq_C_of_natDegree_le_zero (natDegree_le_iff_coeff_eq_zero.mpr
    ((degree_lt_iff_coeff_zero p 1).mp (mem_degreeLT.mp hp)))
  have h0 := h 0 (by simp); have h1 := h 1 (by simp)
  rw [hc, eval_C] at h0 h1
  linarith

/-- Histograms and the density 1/2 + x. -/
example : ∃ c > 0, ∀ᶠ n : ℕ in atTop, ENNReal.ofReal (c * (n:ℝ) ^ (-(2 * (1:ℕ) / (2 * (1:ℕ) + 1)) : ℝ)) ≤
    ∫⁻ X, ENNReal.ofReal (best (separateSpaces 1) (fun x => 1/2 + x) X) ∂sampling (fun x => 1/2 + x) n :=
  separate_lower le_rfl line_density (ContDiff.hs le_rfl (by fun_prop)) line_not_const

/-- The corrected pilot of the example for `oneStep_rate` beats the best histogram. -/
example : ∃ K : ℕ → ℕ, (∀ n, 0 < K n) ∧ Tendsto (fun n : ℕ => (∫⁻ X, ENNReal.ofReal (loss (fun x => 1/2 + x)
    (oneStep (pieces 1 (equalCuts (K n))) X fun x => 12 * (mean X id - 1/2) * x)) ∂sampling (fun x => 1/2 + x) n) /
      ∫⁻ X, ENNReal.ofReal (best (separateSpaces 1) (fun x => 1/2 + x) X) ∂sampling (fun x => 1/2 + x) n)
        atTop (𝓝 0) :=
  oneStep_beats le_rfl line_density (ContDiff.hs le_rfl (by fun_prop)) line_not_const
    (𝒱 := separateSpaces 1) ⟨_, ∅, by simp, rfl⟩ (fun _ ⟨Z, _, h⟩ => ⟨Z, h ▸ .pieces le_rfl Z, h.le⟩) (fun _ _ _ => ContDiff.hs le_rfl (by fun_prop)) line_pilot

theorem square_density : Density fun x => 3 * x ^ 2 where
  nonneg x _ := by positivity
  mass := by rw [intervalIntegral.integral_const_mul, integral_pow]; norm_num

theorem square_not_line : ¬ ∃ p ∈ degreeLT ℝ 2, ∀ x ∈ Icc (0:ℝ) 1, 3 * x ^ 2 = p.eval x := by
  rintro ⟨p, hp, h⟩
  have hc := eq_X_add_C_of_natDegree_le_one (natDegree_le_iff_coeff_eq_zero.mpr
    ((degree_lt_iff_coeff_zero p 2).mp (mem_degreeLT.mp hp)))
  have h0 := h 0 (by simp); have h1 := h 1 (by simp); have h2 := h (1/2) (by norm_num)
  rw [hc] at h0 h1 h2
  simp only [eval_add, eval_mul, eval_C, eval_X] at h0 h1 h2
  linarith

/-- Separate and continuous lines and the density 3x². -/
example : ∃ c > 0, ∀ᶠ n : ℕ in atTop, ENNReal.ofReal (c * (n:ℝ) ^ (-(2 * (2:ℕ) / (2 * (2:ℕ) + 1)) : ℝ)) ≤
    ∫⁻ X, ENNReal.ofReal (best (separateSpaces 2) (fun x => 3 * x ^ 2) X) ∂sampling (fun x => 3 * x ^ 2) n :=
  separate_lower one_le_two square_density (ContDiff.hs one_le_two (by fun_prop)) square_not_line

example : ∃ c > 0, ∀ᶠ n : ℕ in atTop, ENNReal.ofReal (c * (n:ℝ) ^ (-(2 * (2:ℕ) / (2 * (2:ℕ) + 1)) : ℝ)) ≤
    ∫⁻ X, ENNReal.ofReal (best (smoothSpaces 2) (fun x => 3 * x ^ 2) X) ∂sampling (fun x => 3 * x ^ 2) n :=
  smooth_lower one_le_two square_density (ContDiff.hs one_le_two (by fun_prop)) square_not_line

/-! ## Equal knots have the rate, for the density 3x² -/

/-- Separate and continuous lines with cuts at j/(4K). -/
example : ∃ C > 0, ∃ K : ℕ → ℕ, ∀ n, 0 < n → ∀ V ∈ ({pieces 2 (equalCuts (2 * 2 * K n)),
    smooth 2 (equalCuts (2 * 2 * K n))} : Set (Submodule ℝ Fun)),
    ∫⁻ X, ENNReal.ofReal (loss (fun x => 3 * x ^ 2) (fit V X)) ∂sampling (fun x => 3 * x ^ 2) n ≤
      ENNReal.ofReal (C * (n:ℝ) ^ (-(2 * (2:ℕ) / (2 * (2:ℕ) + 1)) : ℝ)) := by
  obtain ⟨C, hC, K, h⟩ := equal_upper one_le_two square_density (ContDiff.hs one_le_two (by fun_prop))
  refine ⟨C, hC, K, fun n hn V hV => ?_⟩
  rcases hV with rfl | rfl
  · exact (h n hn).2 _ (.pieces one_le_two _) le_rfl
  · exact (h n hn).2 _ (.smooth one_le_two _) fun _ hv => hv.1

example := smooth_order one_le_two square_density (ContDiff.hs one_le_two (by fun_prop)) square_not_line
example := separate_order le_rfl line_density (ContDiff.hs le_rfl (by fun_prop)) line_not_const

/-! ## Smooth splines copy separate pieces -/

/-- Two separate lines that meet at 1/2, for the density 3x². Two knots for a continuous line are enough, for any
sample. -/
example (hX : ∀ i, X i ∈ Ico (0:ℝ) 1) {ε : ℝ} (hε : 0 < ε) : ∃ Z : Finset ℝ, (∀ z ∈ Z, z ∈ Ioo (0:ℝ) 1) ∧ #Z ≤ 2 ∧
    loss (fun x => 3 * x ^ 2) (fit (smooth 2 Z) X) < loss (fun x => 3 * x ^ 2) (fit (pieces 2 {1/2}) X) + ε :=
  smooth_copies (s := 2) (Z := {1/2}) one_le_two (by norm_num) hX
    (by fun_prop : Continuous fun x : ℝ => 3 * x ^ 2).continuousOn.square hε
