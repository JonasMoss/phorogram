module

public import SampleMenu.Chain

/-! # Count errors in a window

`window_osc`: one random variable W bounds the squared count errors of all intervals inside a given
window, and its second moment is at most a multiple of the square of the mean count. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.SampleMenu
open GeneralPilot SharpRisk GridGeneral

theorem window_osc : ∃ M : ℝ, 1 ≤ M ∧ ∀ (f g : ℝ → ℝ), Dens f g → ∀ (n : ℕ) (p q : ℝ), 2 ≤ n →
    0 ≤ p → p ≤ q → q ≤ 1 → supBd g * (q-p) ≤ 1/2 →
    ∃ W : (Fin n → ℝ) → ℝ, (∀ X, 0 ≤ W X) ∧ Integrable W (iidLaw (densLaw f) n) ∧
      Integrable (fun X => W X ^ 2) (iidLaw (densLaw f) n) ∧
      ∫ X, W X ^ 2 ∂iidLaw (densLaw f) n ≤ M * (n * (supBd g * (q-p)) + 1)^2 ∧
      ∫ X, W X ∂iidLaw (densLaw f) n ≤ M * (n * (supBd g * (q-p)) + 1) ∧
      ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ l r, p ≤ l → l ≤ r → r ≤ q →
        (n * massErr f X l r)^2 ≤ W X := by
  obtain ⟨M, hM, h⟩ := window_pairs
  refine ⟨M, hM, fun f g hD n p q hn hp hpq hq hw => ?_⟩
  have := hD.prob
  have h1 : prim f q - prim f p ≤ supBd g * (q-p) := dens_mass_le hD hp hpq hq
  have h0 : 0 ≤ prim f q - prim f p := sub_nonneg.2 (hD.mono hpq)
  obtain ⟨K, -, hK0, hKi, hKe, hK⟩ := h f g hD n hn p q hp hpq hq (h1.trans hw)
  have hKe' : ∫ X, K X ∂iidLaw (densLaw f) n ≤ M * (n * (supBd g * (q-p)) + 1)^2 := by
    refine hKe.trans ?_
    gcongr
  have ha : 0 ≤ n * (supBd g * (q-p)) + 1 := by linarith [mul_nonneg n.cast_nonneg (h0.trans h1)]
  obtain ⟨s1, s2⟩ := mean_sqrt hKi hK0 ha hKe'
  have e (X : Fin n → ℝ) : √(K X) ^ 2 = K X := Real.sq_sqrt (hK0 X)
  refine ⟨fun X => √(K X), fun X => Real.sqrt_nonneg _, s1, by simpa only [e] using hKi,
    by simpa only [e] using hKe', s2.trans ?_, ?_⟩
  · refine mul_le_mul_of_nonneg_right ?_ ha
    rw [Real.sqrt_le_left (by linarith)]; nlinarith
  · filter_upwards [hK] with X hX l r h2 h3 h4
    refine Real.le_sqrt_of_sq_le (le_of_eq_of_le ?_ (hX l r h2 h3 h4))
    ring

end OracleCount.SampleMenu
