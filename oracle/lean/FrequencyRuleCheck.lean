import FrequencyRule

/-! Audit of the penalized histogram. Run with
`lake env lean oracle/lean/FrequencyRuleCheck.lean`. -/

open MeasureTheory Set Filter
open OracleCount OracleCount.GeneralPilot OracleCount.SharpRisk OracleCount.FrequencyRule
open scoped Topology

#print axioms freq_pilot
#print axioms freq_small
#print axioms exists_window
#print axioms short_competitor
#print axioms freq_fits
#print axioms low_fits
#print axioms penalized_sharp
#print axioms excess_of_sharp
#print axioms free_fits
#print axioms free_bound
#print axioms free_cv_fits
#print axioms free_sharp
#print axioms free_cv_sharp

/-! The main theorem with the definitions of the rule written out. The constant is the one in the
sharp oracle risk. -/

noncomputable section

/-- The projection of h on 1, √2 cos πx, …, √2 cos πmx. -/
def P (m : ℕ) (h : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ t in (0:ℝ)..1, (1 + ∑ k ∈ Finset.range m,
    2 * Real.cos (Real.pi * (k+1) * x) * Real.cos (Real.pi * (k+1) * t)) * h t

def crit {n : ℕ} (X : Fin n → ℝ) (m : ℕ) (Λ : ℝ) (B : Bins) : ℝ :=
  (∫ x in (0:ℝ)..1, histogram X B x ^ 2) - 2 * ((∑ i, histogram X B (X i)) / n) +
    Λ * ∫ x in (0:ℝ)..1, (histogram X B x - P m (histogram X B) x) ^ 2

example {τ : ℕ → ℝ} (h0 : ∀ n, 0 < τ n)
    (hτ : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * τ n) atTop (𝓝 0)) :
    ∃ (m : ∀ n : ℕ, (Fin n → ℝ) → ℕ) (B : ∀ n : ℕ, (Fin n → ℝ) → Bins),
      (∀ n X, 1 ≤ n → ((m n X : ℕ) : ℝ) ≤ (n:ℝ)^(1/3:ℝ) ∧
        FreePartition (B n X) ∧
        (∀ e ∈ B n X, e.2 - e.1 ≤ ((n:ℝ)^(1/3:ℝ) / m n X)^(1/4:ℝ) / (n:ℝ)^(1/3:ℝ)) ∧
        ∀ C, FreePartition C →
          (∀ e ∈ C, e.2 - e.1 ≤ ((n:ℝ)^(1/3:ℝ) / m n X)^(1/4:ℝ) / (n:ℝ)^(1/3:ℝ)) →
          crit X (m n X) (4 * ((n:ℝ)^(1/3:ℝ) / m n X)) (B n X) ≤
            crit X (m n X) (4 * ((n:ℝ)^(1/3:ℝ) / m n X)) C + τ n) ∧
      ∀ f : ℝ → ℝ, H1Density f →
        (∀ᶠ n in atTop, Integrable (fun X => histLoss f X (B n X)) (sampleLaw f n)) ∧
        Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) *
            ∫ X, (∫ x in (0:ℝ)..1, (histogram X (B n X) x - f x)^2) ∂sampleLaw f n) atTop
          (𝓝 (sharpC * ∫ x in (0:ℝ)..1, (f x * |deriv f x|)^(2/3:ℝ))) ∧
        Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, oracleLoss f X ∂sampleLaw f n) atTop
          (𝓝 (sharpC * ∫ x in (0:ℝ)..1, (f x * |deriv f x|)^(2/3:ℝ))) ∧
        Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) *
          ∫ X, (histLoss f X (B n X) - oracleLoss f X) ∂sampleLaw f n) atTop (𝓝 0) := by
  obtain ⟨s, B, -, hB, h⟩ := penalized_sharp h0 hτ
  refine ⟨fun n X => 2^(s n X : ℕ), B, fun n X hn => ?_, fun f hf => ⟨(h f hf).2.1, (h f hf).2.2,
    oracle_tendsto hf, excess_of_sharp hf (h f hf).2.1 (h f hf).2.2⟩⟩
  obtain ⟨⟨h1, h2⟩, h3⟩ := hB n hn X
  refine ⟨?_, h1, h2, fun C hC hC' => h3 C ⟨hC, hC'⟩⟩
  have h5 : ⌊cbrt n⌋₊ ≠ 0 := (Nat.floor_pos.2 (cbrt_ge_one hn)).ne'
  have h4 : 2^(s n X : ℕ) ≤ ⌊cbrt n⌋₊ :=
    (Nat.pow_le_pow_right two_pos (Nat.lt_succ_iff.1 (s n X).isLt)).trans (Nat.pow_log_le_self 2 h5)
  exact (Nat.cast_le.2 h4).trans (Nat.floor_le (zero_le_one.trans (cbrt_ge_one hn)))

/-- Without a bound on the bins: one rule for each Λ, over all finite partitions of [0,1]. -/
example {τ : ℕ → ℝ} (h0 : ∀ n, 0 < τ n)
    (hτ : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * τ n) atTop (𝓝 0)) :
    ∃ (m : ∀ n : ℕ, (Fin n → ℝ) → ℕ) (B : ℝ → ∀ n : ℕ, (Fin n → ℝ) → Bins),
      (∀ Λ, 1 ≤ Λ → ∀ n X, FreePartition (B Λ n X) ∧ ∀ C, FreePartition C →
        crit X (m n X) Λ (B Λ n X) ≤ crit X (m n X) Λ C + τ n) ∧
      ∀ f : ℝ → ℝ, H1Density f → ∃ K : ℝ, 0 < K ∧ ∀ Λ, 8 ≤ Λ → ∀ η : ℝ, 0 < η →
        ∀ᶠ n : ℕ in atTop, Integrable (fun X => histLoss f X (B Λ n X)) (sampleLaw f n) ∧
          limitRisk f - η ≤ (n:ℝ)^(2/3:ℝ) * ∫ X, histLoss f X (B Λ n X) ∂sampleLaw f n ∧
          (n:ℝ)^(2/3:ℝ) * ∫ X, histLoss f X (B Λ n X) ∂sampleLaw f n ≤
            (1 + 8/Λ) * limitRisk f + K/Λ + η := by
  obtain ⟨s, B, -, hB, h⟩ := free_cv_sharp h0 hτ
  refine ⟨fun n X => 2^(s n X : ℕ), B, fun Λ hΛ n X => hB Λ hΛ n X, fun f hf => ?_⟩
  obtain ⟨-, K, hK, hb⟩ := h f hf
  exact ⟨K, hK, hb⟩
end
