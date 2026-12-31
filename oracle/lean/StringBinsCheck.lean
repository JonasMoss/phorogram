import StringBins.FewBins
import StringBins.LocalCount
import StringBins.Count
import TautString.Exists

/-! Audit of the bounds for a partition with as many bins as the taut string, with an example. Run
with `lake env lean oracle/lean/StringBinsCheck.lean`. -/

open MeasureTheory Set Filter Real
open OracleCount OracleCount.GeneralPilot OracleCount.SharpRisk OracleCount.TautString
open OracleCount.Budget OracleCount.EdgePlaces OracleCount.StringBins OracleCount.Information
open scoped Topology

#print axioms price_le
#print axioms curve_le
#print axioms theta_integrable
#print axioms best_partition
#print axioms vertex_rate
#print axioms local_count
#print axioms string_count
#print axioms string_beaten

theorem density_monotone : PiecewiseMonotone density := by
  refine ⟨1, fun i => (i:ℝ), Nat.mono_cast, by simp, by simp, fun i _ => .inl ?_⟩
  intro x _ y _ h
  unfold density; linarith

theorem density_theta_int : ∫ x in (0:ℝ)..1, theta density x = ∫ x in (0:ℝ)..1, (x + 1/2)^(-(1/3):ℝ) := by
  refine intervalIntegral.integral_congr fun x hx => ?_
  rw [uIcc_of_le zero_le_one] at hx
  have hd : deriv density x = 1 := by
    have : HasDerivAt density 1 x := by
      unfold density; exact (hasDerivAt_id x).const_add (1/2)
    exact this.deriv
  have hx0 : 0 ≤ x + 1/2 := by linarith [hx.1]
  simp only [theta, hd]
  rw [Real.rpow_neg hx0, ← Real.inv_rpow hx0]
  congr 1; unfold density; norm_num [add_comm]

theorem density_theta : 1.327 * ∫ x in (0:ℝ)..1, theta density x ≤ 1.36 := by
  rw [density_theta_int, intervalIntegral.integral_comp_add_right (fun x => x^(-(1/3):ℝ)),
    integral_rpow (.inl (by norm_num))]
  have h1 : (1+1/2:ℝ)^(-(1/3)+1:ℝ) ≤ 1.3104 := by
    refine le_of_pow_le_pow_left₀ three_ne_zero (by norm_num) ?_
    rw [← Real.rpow_mul_natCast (by norm_num)]; norm_num
  have h2 : 0.6299 ≤ (0+1/2:ℝ)^(-(1/3)+1:ℝ) := by
    refine le_of_pow_le_pow_left₀ three_ne_zero (by positivity) ?_
    rw [← Real.rpow_mul_natCast (by norm_num)]; norm_num
  norm_num at *; linarith

/-- For f(x) = 1/2 + x the best histogram with at most 1.36 n^(1/3) bins has less than 0.82 times the
loss G ∫(f|f'|)^(2/3) n^(-2/3) of the taut string, with probability at least 1 - C/n². -/
example : AlmostSure.Sure density fun n X =>
    (n:ℝ)^(2/3:ℝ) * budgetLoss density X ⌊(1.36:ℝ) * (n:ℝ)^(1/3:ℝ)⌋₊ <
      0.8195 * (tautG * TautString.roughness density) :=
  best_partition density_h1 density_monotone
    (fun h => by have := h 0 (by simp); norm_num [density] at this) density_theta

theorem density_theta_low : 1.35 < 1.327 * ∫ x in (0:ℝ)..1, theta density x := by
  rw [density_theta_int, intervalIntegral.integral_comp_add_right (fun x => x^(-(1/3):ℝ)),
    integral_rpow (.inl (by norm_num))]
  have h1 : 1.3103 ≤ (1+1/2:ℝ)^(-(1/3)+1:ℝ) := by
    refine le_of_pow_le_pow_left₀ three_ne_zero (by positivity) ?_
    rw [← Real.rpow_mul_natCast (by norm_num)]; norm_num
  have h2 : (0+1/2:ℝ)^(-(1/3)+1:ℝ) ≤ 0.63 := by
    refine le_of_pow_le_pow_left₀ three_ne_zero (by norm_num) ?_
    rw [← Real.rpow_mul_natCast (by norm_num)]; norm_num
  norm_num at *; linarith

theorem half_radius : Radius fun n => (n:ℝ)^(-(1/2):ℝ) where
  large := by
    have h := (tendsto_rpow_atTop (show (0:ℝ) < 1/6 by norm_num)).comp tendsto_natCast_atTop_atTop
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    simp only [Function.comp]
    rw [← Real.rpow_add hn']
    norm_num
  small := ⟨1, .of_forall fun n => (one_mul _).ge⟩

/-- For f(x) = 1/2 + x and the radius n^(-1/2) almost every sample has a taut string for large n. With
probability tending to one it has at least 1.35 n^(1/3) bins, and the best histogram with at most as
many bins has less than 0.82 times its loss. -/
example : ∃ (B : (n : ℕ) → (Fin n → ℝ) → Bins) (v : (n : ℕ) → (Fin n → ℝ) → ℝ × ℝ → ℝ),
    (∀ᶠ n : ℕ in atTop, ∀ᵐ X ∂sampleLaw density n, IsString X ((n:ℝ)^(-(1/2):ℝ)) (B n X) (v n X)) ∧
    Tendsto (fun n : ℕ => (sampleLaw density n).real
      {X | 1.35*(n:ℝ)^(1/3:ℝ) ≤ (B n X).card}) atTop (𝓝 1) ∧
    Tendsto (fun n : ℕ => (sampleLaw density n).real {X |
      (n:ℝ)^(2/3:ℝ) * budgetLoss density X (B n X).card <
        0.8195*(tautG * TautString.roughness density) ∧
      budgetLoss density X (B n X).card <
        0.82*TautString.lossOf density (tautHist X (B n X) (v n X))}) atTop (𝓝 1) := by
  classical
  have key (n : ℕ) (X : Fin n → ℝ) : ∃ p : Bins × (ℝ × ℝ → ℝ),
      (∃ B v, IsString X ((n:ℝ)^(-(1/2):ℝ)) B v) → IsString X ((n:ℝ)^(-(1/2):ℝ)) p.1 p.2 := by
    by_cases h : ∃ B v, IsString X ((n:ℝ)^(-(1/2):ℝ)) B v
    · obtain ⟨B, v, h⟩ := h
      exact ⟨(B, v), fun _ => h⟩
    · exact ⟨(∅, 0), fun h' => (h h').elim⟩
  choose p hp using key
  have hs : ∀ᶠ n : ℕ in atTop, ∀ᵐ X ∂sampleLaw density n,
      IsString X ((n:ℝ)^(-(1/2):ℝ)) (p n X).1 (p n X).2 := by
    filter_upwards [half_radius.enough, eventually_gt_atTop 0] with n h1 h2
    filter_upwards [good_ae density_h1 n] with X h3
    exact hp n X (string_exists' h2 h3.1 h3.2 h1)
  have hin : ∀ᶠ n : ℕ in atTop, ∀ᵐ _ ∂sampleLaw density n,
      (n:ℝ)^(-(1/2):ℝ) ∈ Icc ((n:ℝ)^(-(1/2):ℝ)) ((n:ℝ)^(-(1/2):ℝ)) :=
    .of_forall fun n => ae_of_all _ fun X => ⟨le_rfl, le_rfl⟩
  have hθ := density_theta_low
  refine ⟨fun n X => (p n X).1, fun n X => (p n X).2, hs,
    string_count density_h1 density_monotone half_radius half_radius (fun n => measurable_const) hin hs
      (by nlinarith [TautRange.tautG_digits.1]),
    string_beaten density_h1 density_monotone
      (fun h => by have := h 0 (by simp); norm_num [density] at this)
      half_radius half_radius (fun n => measurable_const) hin hs⟩
