import SlopeRule

/-! Audit of the slope rule. Run with `lake env lean oracle/lean/SlopeRuleCheck.lean`. -/

open MeasureTheory Set Filter
open OracleCount OracleCount.GeneralPilot OracleCount.SharpRisk OracleCount.SlopeRule
open scoped Topology

#print axioms histLoss_slope
#print axioms slope_compare
#print axioms slope_steep
#print axioms slope_flat
#print axioms slope_fits
#print axioms slope_sharp
#print axioms spline_slope
#print axioms spline_sharp

/-! The main theorem with the definitions written out. -/

noncomputable section

/-- The empirical distribution function minus the integral of the histogram. -/
def G {n : ℕ} (X : Fin n → ℝ) (B : Bins) (x : ℝ) : ℝ :=
  (∑ i, if X i < x then (1:ℝ) else 0) / n - ∫ t in (0:ℝ)..x, histogram X B t

def K {n : ℕ} (X : Fin n → ℝ) (s : ℝ → ℝ) (B : Bins) : ℝ :=
  (∫ x in (0:ℝ)..1, histogram X B x ^ 2) - 2 * ∫ x in (0:ℝ)..1, G X B x * s x

example {f : ℝ → ℝ} (h : H1Density f) {n : ℕ} (hn : 0 < n) {X : Fin n → ℝ}
    (hX : ∀ i, X i ∈ Ico (0:ℝ) 1) {B : Bins} (hB : FreePartition B) :
    ∫ x in (0:ℝ)..1, (histogram X B x - f x) ^ 2 =
      K X (deriv f) B + ((∫ x in (0:ℝ)..1, f x ^ 2) - 2 * ((∑ i, f (X i)) / n)) :=
  histLoss_slope h hn hX hB

example {f : ℝ → ℝ} (h : H1Density f) {s : ∀ n : ℕ, (Fin n → ℝ) → ℝ → ℝ}
    (hs : ∀ n X, MemLp (s n X) 2 (volume.restrict (Ioc (0:ℝ) 1)))
    (hi : ∀ᶠ n in atTop, Integrable
      (fun X => ∫ x in (0:ℝ)..1, (s n X x - deriv f x) ^ 2) (sampleLaw f n))
    (hl : Tendsto (fun n => ∫ X, (∫ x in (0:ℝ)..1, (s n X x - deriv f x) ^ 2) ∂sampleLaw f n)
      atTop (𝓝 0))
    {τ : ℕ → ℝ} (hτ : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * τ n) atTop (𝓝 0))
    {η : ℝ} (hη : 0 < η) :
    ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β, β₀ ≤ β → ∀ B : ∀ n : ℕ, (Fin n → ℝ) → Bins,
      (∀ n, Measurable fun X => histLoss f X (B n X)) →
      (∀ᶠ n in atTop, ∀ X, FreePartition (B n X) ∧
        (∀ e ∈ B n X, e.2 - e.1 ≤ β / (n:ℝ)^(1/3:ℝ)) ∧
        ∀ C, FreePartition C → (∀ e ∈ C, e.2 - e.1 ≤ β / (n:ℝ)^(1/3:ℝ)) →
          K X (s n X) (B n X) ≤ K X (s n X) C + τ n) →
      ∀ᶠ n : ℕ in atTop, |(n:ℝ)^(2/3:ℝ) * ∫ X, histLoss f X (B n X) ∂sampleLaw f n -
        sharpC * ∫ x in (0:ℝ)..1, (f x * |deriv f x|)^(2/3:ℝ)| ≤ η := by
  obtain ⟨β₀, h0, H⟩ := slope_sharp h hs (Eventually.of_forall fun _ _ => le_rfl) hi hl hτ hη
  refine ⟨β₀, h0, fun β hβ B hm hB => (H β hβ B hm ?_).mono fun n hn => hn.2⟩
  exact hB.mono fun n hn X => ⟨⟨(hn X).1, (hn X).2.1⟩, fun C hC => (hn X).2.2 C hC.1 hC.2⟩
end
