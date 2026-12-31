import ShortBins.ChargeMain
import CountCurve.Exists
import Mathlib.Tactic

/-! # The charge exists, and an example at the width where the perfect correction fails -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace OracleCount.ShortBins
open SharpRisk GeneralPilot FrequencyRule BinNumber CountCurve

theorem shortPart_meas {n k : ℕ} {c : (Fin n → ℝ) → Fin (k+1) → ℝ} (hc : Measurable c) :
    Measurable fun X => shortPart X (c X) := by
  have hj (j) : Measurable fun X => c X j := (measurable_pi_apply j).comp hc
  exact Finset.measurable_sum _ fun j _ => Measurable.ite
    (measurableSet_le ((hj _).sub (hj _)) measurable_const)
    (((mass_meas (hj _) (hj _)).pow_const 2).div ((hj _).sub (hj _))) measurable_const

/-- Measurable near-best fits exist, and so does a measurable choice by the charge. -/
theorem exists_charged (n : ℕ) {w τ : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) (hτ : 0 < τ) :
    ∃ (c : ∀ k : Numbers w, (Fin n → ℝ) → Fin (k + 1) → ℝ) (K : (Fin n → ℝ) → Numbers w),
      Fits w τ c ∧ ChargedChoice c K := by
  obtain ⟨c, _, hF, _⟩ := exists_perfect (fun x => 1/2 + x) n hw hw1 hτ
  have : Nonempty (Numbers w) := ⟨⟨1, le_rfl, by simpa using hw1⟩⟩
  have := numbers_finite hw
  obtain ⟨K, h1, h2⟩ := exists_least
    (S := fun X k => score X (cutBins (c k X)) + 2*shortPart X (c k X))
    fun k => (hF.score_meas hw k).add ((shortPart_meas (hF.meas k)).const_mul 2)
  exact ⟨c, K, hF, h1, h2⟩

/-- **An example.** For f = 1/2 + x and w = 1/(1000 (n+1)²) there are fits within 1/(n+1) of the best
and a choice by the charge, and it matches hindsight. -/
theorem linear_charge : ∃ (c : ∀ n : ℕ, ∀ k : Numbers (1/(1000*((n:ℝ)+1)^2)), (Fin n → ℝ) → Fin (k + 1) → ℝ)
    (K : ∀ n : ℕ, (Fin n → ℝ) → Numbers (1/(1000*((n:ℝ)+1)^2))),
    (∀ n : ℕ, Fits (1/(1000*((n:ℝ)+1)^2)) (1/((n:ℝ)+1)) (c n)) ∧ (∀ n, ChargedChoice (c n) (K n)) ∧
    Tendsto (fun n : ℕ => (∫ X, listLoss (fun x => 1/2 + x) (c n) (K n X) X ∂sampleLaw (fun x => 1/2 + x) n) /
      ∫ X, hindsight (fun x => 1/2 + x) (c n) X ∂sampleLaw (fun x => 1/2 + x) n) atTop (𝓝 1) := by
  have h0 (n : ℕ) : (1:ℝ) ≤ n+1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  choose c K hc hK using fun n : ℕ => exists_charged n (w := 1/(1000*((n:ℝ)+1)^2)) (by positivity)
    (by rw [div_le_one (by positivity)]; nlinarith [h0 n]) (τ := 1/((n:ℝ)+1)) (by positivity)
  refine ⟨c, K, hc, hK, charge_matches linear_example.1 linear_example.2 ?_ ?_ hc hK⟩
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
    refine ⟨by positivity, le_trans ?_ (Real.one_le_rpow hn1 (by norm_num))⟩
    rw [mul_one_div, div_le_one (by positivity)]; nlinarith
  · exact Eventually.of_forall fun n => by rw [div_le_one (by positivity)]; exact h0 n

end OracleCount.ShortBins
