module

public import GridH1.LevelBound

/-! Sum local marks over arbitrary selected leaves at a cost per tree node. -/

open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridH1

theorem marked_leaves : ∃ D : ℝ, 0 < D ∧ ∀ n N : ℕ, 0 < n →
    ∀ Y : ℕ → Batch → ℝ,
    (∀ k, Measurable[regionField (treeCell N 0 k)] (Y k)) →
    (∀ k, ∫⁻ w, ENNReal.ofReal (exp (Y k w)) ∂poissonSample uniformTime n ≤ 3) →
    ∀ {f g : ℝ → ℝ}, Dens f g →
    ∃ Z : (Fin n → ℝ) → ℝ, Integrable Z (iidLaw (densLaw f) n) ∧ (∀ X, 0 ≤ Z X) ∧
      ∫ X, Z X ∂iidLaw (densLaw f) n ≤ D*(1+log n) ∧
      ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ A : Finset ℕ, (∀ l ∈ A, l < 2^N) →
        ∑ l ∈ A, Y l (times f X) ≤ Z X + 2*(nodes N A:ℝ) := by
  obtain ⟨D, hD, henv⟩ := dens_envelope
  refine ⟨2+log D, by have := log_nonneg hD; linarith, fun n N hn Y hY hFE f g hf => ?_⟩
  let q : ℝ≥0∞ := ENNReal.ofReal (exp (-2))
  let F (k : ℕ) (w : Batch) : ℝ≥0∞ := ENNReal.ofReal (exp (Y k w))
  have hq : q*3 ≤ 1 := by
    have h1 : exp (-2)*3 ≤ 1 := by
      rw [exp_neg, inv_mul_le_iff₀ (exp_pos _)]
      linarith [add_one_le_exp (2:ℝ)]
    rw [show (3:ℝ≥0∞) = ENNReal.ofReal 3 by simp, ← ENNReal.ofReal_mul (exp_pos _).le,
      ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal h1
  have hF (k) : Measurable[regionField (treeCell N 0 k)] (F k) :=
    (hY k).exp.ennreal_ofReal
  have hm : Measurable (treeSum q F N 0) :=
    (treeSum_measurable hF N 0).mono (region_le measurableSet_Ioc) le_rfl
  obtain ⟨Z, hZ, hZ0, hZI, hae⟩ := henv n hn (treeSum q F N 0) 1 hm le_rfl
    (by rw [ENNReal.ofReal_one]; exact treeSum_mean hF hq hFE N 0) hf
  refine ⟨Z, hZ, hZ0, hZI.trans ?_, ?_⟩
  · have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
    have h1 := log_nonneg hn'
    have h2 := log_nonneg hD
    rw [mul_one, log_mul (by positivity) (by positivity), log_sqrt (by positivity)]
    nlinarith [mul_nonneg h1 h2]
  · filter_upwards [hae] with X hX A hA
    rcases A.eq_empty_or_nonempty with rfl | hne
    · simp [nodes, hZ0 X]
    have h1 := tree_path (q := q) (le_trans (le_mul_of_one_le_right zero_le (by norm_num)) hq) F
      (times f X) N 0 A hne fun l hl => Nat.div_eq_of_lt (hA l hl)
    have h2 : ∏ l ∈ A, F l (times f X) =
        ENNReal.ofReal (exp (∑ l ∈ A, Y l (times f X))) := by
      rw [Real.exp_sum, ENNReal.ofReal_prod_of_nonneg (fun _ _ => (exp_pos _).le)]
    rw [h2, ← ENNReal.ofReal_pow (exp_pos _).le, ← ENNReal.ofReal_mul (by positivity),
      ← exp_natCast_mul, ← exp_add] at h1
    have h3 := hX _ h1
    linarith

end OracleCount.GridH1
