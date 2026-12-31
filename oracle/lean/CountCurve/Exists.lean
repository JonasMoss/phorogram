import CountCurve.WideRegime

/-! # Fits and perfect choices exist, and the least width n^(-1/4) -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace OracleCount.CountCurve
open BinNumber GeneralPilot FrequencyRule

/-- Measurable near-best fits for every number of bins exist, and so does a measurable choice by
the perfect correction. -/
theorem exists_perfect (f : ℝ → ℝ) (n : ℕ) {w τ : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) (hτ : 0 < τ) :
    ∃ (c : ∀ k : Numbers w, (Fin n → ℝ) → Fin (k + 1) → ℝ) (K : (Fin n → ℝ) → Numbers w),
      Fits w τ c ∧ PerfectChoice f c K := by
  classical
  choose c hc hb using fun k : Numbers w => exists_nearBest n hw k.2.1 k.2.2 hτ
  have hF : Fits w τ c := ⟨hc, hb⟩
  have : Nonempty (Numbers w) := ⟨⟨1, le_rfl, by simpa using hw1⟩⟩
  have := numbers_finite hw
  obtain ⟨e, he⟩ := exists_surjective_nat (Numbers w)
  let S (X : Fin n → ℝ) (k : Numbers w) : ℝ := score X (cutBins (c k X)) + meanGap f c k
  have hS (k) : Measurable fun X => S X k := (hF.score_meas hw k).add_const _
  have hex (X) : ∃ m, ∀ k, S X (e m) ≤ S X k := by
    obtain ⟨k, hk⟩ := Finite.exists_min (S X)
    obtain ⟨m, rfl⟩ := he k
    exact ⟨m, hk⟩
  have hN : Measurable fun X => Nat.find (hex X) := measurable_find hex fun m => by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun k => measurableSet_le (hS _) (hS k)
  exact ⟨c, fun X => e (Nat.find (hex X)), hF,
    fun k => hN (MeasurableSet.of_discrete (s := {m | e m = k})), fun X => Nat.find_spec (hex X)⟩

/-- **The perfect correction matches hindsight at least widths well above n^(-1/3).** Draw n
observations independently from a positive nonconstant C¹ density f on [0,1]. Let the least width
w tend to zero with n^(1/3) w → ∞. For every k with k w ≤ 1 fit k bins of width at least w, with a
training score within τ of the least possible, where n w τ → 0. Let K minimise the training score
plus its exact mean gap to the test score. Then the mean loss at K, divided by the mean of the
least loss over k, tends to one. -/
theorem perfect_wide {f : ℝ → ℝ} (h : FactorFour.Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1)
    {w τ : ℕ → ℝ} (hw : ∀ n, 0 < w n) (hw0 : Tendsto w atTop (𝓝 0))
    (hbig : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ) * w n) atTop atTop) (hτ : ∀ n, 0 ≤ τ n)
    (hτ0 : Tendsto (fun n : ℕ => n * w n * τ n) atTop (𝓝 0))
    {c : ∀ n, ∀ k : Numbers (w n), (Fin n → ℝ) → Fin (k + 1) → ℝ}
    (hc : ∀ n, Fits (w n) (τ n) (c n)) {K : ∀ n, (Fin n → ℝ) → Numbers (w n)}
    (hK : ∀ n, PerfectChoice f (c n) (K n)) :
    Tendsto (fun n => (∫ X, listLoss f (c n) (K n X) X ∂sampleLaw f n) /
      ∫ X, hindsight f (c n) X ∂sampleLaw f n) atTop (𝓝 1) := by
  refine ratio_wide h hne (N := id) hw hw0 hτ hτ0 ?_ hc hK
  have := (tendsto_pow_atTop (three_ne_zero)).comp hbig
  refine this.congr fun n => ?_
  simp only [Function.comp, id, mul_pow]
  rw [← Real.rpow_natCast ((n:ℝ)^(1/3:ℝ)), ← Real.rpow_mul (Nat.cast_nonneg n)]
  norm_num

/-- The density 1/2 + x satisfies the hypotheses on f. -/
theorem linear_density : FactorFour.Density (fun x => 1/2 + x) ∧ ∃ x ∈ Icc (0:ℝ) 1, 1/2 + x ≠ 1 := by
  refine ⟨⟨ContDiff.contDiffOn (by fun_prop), fun x hx => by linarith [hx.1], ?_⟩,
    0, by simp, by norm_num⟩
  rw [intervalIntegral.integral_add (by simp) (by simp)]; norm_num

end OracleCount.CountCurve
