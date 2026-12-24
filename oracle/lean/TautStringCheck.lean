import TautString

/-! Audit of the taut string histogram. Run with
`lake env lean oracle/lean/TautStringCheck.lean`. -/

open MeasureTheory Set Filter
open OracleCount OracleCount.GeneralPilot OracleCount.SharpRisk OracleCount.TautString
open scoped Topology

#print axioms string_exists
#print axioms string_unique
#print axioms string_minimizes
#print axioms OracleCount.TautString.slope_tendsto
#print axioms taut_string_risk
#print axioms taut_string_rule
#print axioms tautG_pos
#print axioms argmax_unique
#print axioms chernoff_constant

/-- The usual radius n^{-1/2} is allowed. -/
theorem root_radius : Radius fun n => (n:ℝ)^(-(1/2):ℝ) where
  large := by
    have h := (tendsto_rpow_atTop (show (0:ℝ) < 1/6 by norm_num)).comp tendsto_natCast_atTop_atTop
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    simp only [Function.comp]
    rw [← Real.rpow_add hn']
    norm_num
  small := ⟨1, Eventually.of_forall fun n => (one_mul _).ge⟩

/-- For the radius n^{-1/2} there is one measurable rule H, which is the taut string histogram of
almost every sample, with the limit for every piecewise monotone density in H¹[0,1]. The oracle
has the constant sharpC in place of tautG. -/
example : ∃ H : (n : ℕ) → (Fin n → ℝ) → ℝ → ℝ,
    (∀ᶠ n in atTop, ∀ X : Fin n → ℝ, Function.Injective X → (∀ i, X i ∈ Ioo (0:ℝ) 1) →
      ∃ B v, IsString X ((n:ℝ)^(-(1/2):ℝ)) B v ∧ tautHist X B v = H n X) ∧
    ∀ f : ℝ → ℝ, H1Density f → PiecewiseMonotone f →
      Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) *
        ∫ X, (∫ x in (0:ℝ)..1, (H n X x - f x)^2) ∂sampleLaw f n) atTop
        (𝓝 (tautG * ∫ x in (0:ℝ)..1, (f x * |deriv f x|)^(2/3:ℝ))) ∧
      Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, oracleLoss f X ∂sampleLaw f n) atTop
        (𝓝 (sharpC * ∫ x in (0:ℝ)..1, (f x * |deriv f x|)^(2/3:ℝ))) := by
  obtain ⟨S, H, -, -, h, hf⟩ := taut_string_rule root_radius
  refine ⟨H, ?_, fun f h1 h2 => ⟨(hf f h1 h2).1, oracle_tendsto h1⟩⟩
  filter_upwards [h] with n hn X hX hX1
  obtain ⟨B, v, hB, -, hH⟩ := hn X hX hX1
  exact ⟨B, v, hB, hH⟩
