import TautRange.Digits
import TautRange.Few

/-! Audit of the bounds for the constant of the taut string, with an example. Run with
`lake env lean oracle/lean/TautRangeCheck.lean`. -/

open MeasureTheory Set Filter Real
open OracleCount OracleCount.GeneralPilot OracleCount.SharpRisk OracleCount.TautString
open OracleCount.TautRange OracleCount.Information
open scoped Topology

#print axioms tautG_eq
#print axioms tautG_between
#print axioms classicalK_eq
#print axioms mean_between
#print axioms tautG_digits
#print axioms tautG_ratio
#print axioms string_between
#print axioms string_not_best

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

theorem density_monotone : PiecewiseMonotone density := by
  refine ⟨1, fun i => (i:ℝ), Nat.mono_cast, by simp, by simp, fun i _ => .inl ?_⟩
  intro x _ y _ h
  unfold density; linarith

/-- For f(x) = 1/2 + x and the radius n^{-1/2} the string has more than 2.04 times the risk of the
best histogram for the sample, and less than 0.81 times that of every partition fixed before the data. -/
example : ∃ H : (n : ℕ) → (Fin n → ℝ) → ℝ → ℝ, ∀ᶠ n in atTop,
    2.04 * (∫ X, oracleLoss density X ∂sampleLaw density n) <
      ∫ X, (∫ x in (0:ℝ)..1, (H n X x - density x)^2) ∂sampleLaw density n ∧
    ∫ X, (∫ x in (0:ℝ)..1, (H n X x - density x)^2) ∂sampleLaw density n <
      0.81 * fixedRisk density n := by
  obtain ⟨H, -, h⟩ := string_between root_radius
  exact ⟨H, h density density_h1 density_monotone ⟨0, by simp, by norm_num [density]⟩⟩

/-- For f(x) = 1/2 + x some rule with O(n^{1/3}) bins has less than 1/2.04 times the constant of the
string. -/
example : ∃ (l : ℝ) (H : (n : ℕ) → (Fin n → ℝ) → Bins),
    (∀ n X, FreePartition (H n X) ∧ (H n X).card ≤ max 1 ⌊l*(n:ℝ)^(1/3:ℝ)⌋₊) ∧
    ∃ c, Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, histLoss density X (H n X) ∂sampleLaw density n)
      atTop (𝓝 c) ∧ 2.04 * c < tautG * TautString.roughness density := by
  obtain ⟨H, h1, h2⟩ := string_not_best
  obtain ⟨l, h3, hl⟩ := ((h2 density density_h1 density_monotone
    ⟨0, by simp, by norm_num [density]⟩).and (eventually_gt_atTop 0)).exists
  exact ⟨l, H l, h1 l hl, _, h3⟩
