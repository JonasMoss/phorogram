import CountCurve.Choice
import FactorFour.Main

/-! # Fits and perfect choices exist -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace OracleCount.CountCurve
open BinNumber GeneralPilot FrequencyRule

/-- A measurable choice of the least of finitely many measurable numbers. -/
theorem exists_least {Ω : Type*} [MeasurableSpace Ω] {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    {S : Ω → Numbers w → ℝ} (hS : ∀ k, Measurable fun X => S X k) :
    ∃ K : Ω → Numbers w, (∀ k, MeasurableSet {X | K X = k}) ∧ ∀ X k, S X (K X) ≤ S X k := by
  classical
  have : Nonempty (Numbers w) := ⟨⟨1, le_rfl, by simpa using hw1⟩⟩
  have := numbers_finite hw
  obtain ⟨e, he⟩ := exists_surjective_nat (Numbers w)
  have hex (X) : ∃ m, ∀ k, S X (e m) ≤ S X k := by
    obtain ⟨k, hk⟩ := Finite.exists_min (S X)
    obtain ⟨m, rfl⟩ := he k
    exact ⟨m, hk⟩
  have hN : Measurable fun X => Nat.find (hex X) := measurable_find hex fun m => by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun k => measurableSet_le (hS _) (hS k)
  exact ⟨fun X => e (Nat.find (hex X)),
    fun k => hN (MeasurableSet.of_discrete (s := {m | e m = k})), fun X => Nat.find_spec (hex X)⟩

/-- Measurable near-best fits for every number of bins exist, and so does a measurable choice by
the perfect correction. -/
theorem exists_perfect (f : ℝ → ℝ) (n : ℕ) {w τ : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) (hτ : 0 < τ) :
    ∃ (c : ∀ k : Numbers w, (Fin n → ℝ) → Fin (k + 1) → ℝ) (K : (Fin n → ℝ) → Numbers w),
      Fits w τ c ∧ PerfectChoice f c K := by
  choose c hc hb using fun k : Numbers w => exists_nearBest n hw k.2.1 k.2.2 hτ
  have hF : Fits w τ c := ⟨hc, hb⟩
  obtain ⟨K, h1, h2⟩ := exists_least hw hw1
    (S := fun X k => score X (cutBins (c k X)) + meanGap f c k)
    fun k => (hF.score_meas hw k).add_const _
  exact ⟨c, K, hF, h1, h2⟩

/-- The density 1/2 + x satisfies the hypotheses on f. -/
theorem linear_density : FactorFour.Density (fun x => 1/2 + x) ∧ ∃ x ∈ Icc (0:ℝ) 1, 1/2 + x ≠ 1 := by
  refine ⟨⟨ContDiff.contDiffOn (by fun_prop), fun x hx => by linarith [hx.1], ?_⟩,
    0, by simp, by norm_num⟩
  rw [intervalIntegral.integral_add (by simp) (by simp)]; norm_num

end OracleCount.CountCurve
