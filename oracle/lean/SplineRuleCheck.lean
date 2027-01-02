import SplineRule

/-! Audit of the spline rules. Run with `lake env lean oracle/lean/SplineRuleCheck.lean`. -/

open MeasureTheory Set Polynomial SplineRule
open scoped Nat Finset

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
#print axioms integral_parts
#print axioms poly_far
#print axioms exists_near
#print axioms merge_crit
#print axioms flat_far
#print axioms flat_loss
#print axioms power_density
#print axioms flat_error
#print axioms limit_needed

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
