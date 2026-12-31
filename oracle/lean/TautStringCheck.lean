import TautString
import H1Counts.Public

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
#print axioms any_tube_l1
#print axioms any_tube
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

/-- Every constant multiple of n^{-1/2} is allowed. -/
theorem multiple_radius {c : ℝ} (hc : 0 < c) : Radius fun n => c * (n:ℝ)^(-(1/2):ℝ) where
  large := by
    refine (root_radius.large.const_mul_atTop hc).congr fun n => ?_
    ring
  small := ⟨c, .of_forall fun n => le_rfl⟩

theorem half_monotone : PiecewiseMonotone Information.density := by
  refine ⟨1, fun i => (i:ℝ), Nat.mono_cast, by simp, by simp, fun i _ => .inl ?_⟩
  intro x _ y _ h
  unfold Information.density; linarith

/-- An example for `any_tube_l1`, with f(x) = 1/2 + x. The radius is c n^{-1/2}, and the sample
chooses c between 0.151 and 1.137 in any measurable way. For large n the string exists for almost
every sample, and n^{2/3} times its loss tends in mean to the constant of a fixed radius. -/
example (c : (n : ℕ) → (Fin n → ℝ) → ℝ) (hc : ∀ n, Measurable (c n))
    (h : ∀ n X, c n X ∈ Icc (0.151:ℝ) 1.137) :
    ∃ (B : (n : ℕ) → (Fin n → ℝ) → Bins) (v : (n : ℕ) → (Fin n → ℝ) → ℝ × ℝ → ℝ),
      (∀ᶠ n : ℕ in atTop, ∀ᵐ X ∂sampleLaw Information.density n,
        IsString X (c n X * (n:ℝ)^(-(1/2):ℝ)) (B n X) (v n X)) ∧
      Tendsto (fun n : ℕ => ∫ X, |(n:ℝ)^(2/3:ℝ) *
        lossOf Information.density (tautHist X (B n X) (v n X)) -
        tautG * TautString.roughness Information.density| ∂sampleLaw Information.density n) atTop (𝓝 0) := by
  classical
  let r (n : ℕ) (X : Fin n → ℝ) : ℝ := c n X * (n:ℝ)^(-(1/2):ℝ)
  have hl := multiple_radius (show (0:ℝ) < 0.151 by norm_num)
  have hin (n X) : r n X ∈ Icc (0.151 * (n:ℝ)^(-(1/2):ℝ)) (1.137 * (n:ℝ)^(-(1/2):ℝ)) :=
    ⟨mul_le_mul_of_nonneg_right (h n X).1 (by positivity),
      mul_le_mul_of_nonneg_right (h n X).2 (by positivity)⟩
  have he (n) (X : Fin n → ℝ) : ∃ p : Bins × (ℝ × ℝ → ℝ),
      (∃ B v, IsString X (r n X) B v) → IsString X (r n X) p.1 p.2 := by
    by_cases h : ∃ B v, IsString X (r n X) B v
    · obtain ⟨B, v, h⟩ := h; exact ⟨(B, v), fun _ => h⟩
    · exact ⟨(∅, 0), fun h' => absurd h' h⟩
  choose p hp using he
  have hs : ∀ᶠ n : ℕ in atTop, ∀ᵐ X ∂sampleLaw Information.density n,
      IsString X (r n X) (p n X).1 (p n X).2 := by
    filter_upwards [hl.enough, eventually_gt_atTop 0] with n h1 hn
    filter_upwards [good_ae Information.density_h1 n] with X hX
    exact hp n X (string_exists' hn hX.1 hX.2 (h1.trans (by linarith [(hin n X).1])))
  exact ⟨fun n X => (p n X).1, fun n X => (p n X).2, hs,
    (any_tube_l1 Information.density_h1 half_monotone hl (multiple_radius (by norm_num))
      (fun n => (hc n).mul_const _) (.of_forall fun n => ae_of_all _ (hin n)) _ _ hs).1⟩
