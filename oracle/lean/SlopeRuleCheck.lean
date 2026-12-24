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
#print axioms slope_sharp_grow
#print axioms exists_grow
#print axioms spline_slope
#print axioms spline_sharp
#print axioms spline_sharp_grow
#print axioms exists_slopeFit
#print axioms flat_loss
#print axioms cap_needed
#print axioms exists_minorant
#print axioms IsMinorant.convexOn
#print axioms IsMinorant.greatest
#print axioms steep_limit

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

/-- A growing bound on the bins gives the exact limit. -/
example {f : ℝ → ℝ} (h : H1Density f) {s : ∀ n : ℕ, (Fin n → ℝ) → ℝ → ℝ}
    (hs : ∀ n X, MemLp (s n X) 2 (volume.restrict (Ioc (0:ℝ) 1)))
    (hi : ∀ᶠ n in atTop, Integrable
      (fun X => ∫ x in (0:ℝ)..1, (s n X x - deriv f x) ^ 2) (sampleLaw f n))
    {τ : ℕ → ℝ} (hτ : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * τ n) atTop (𝓝 0))
    {β : ℕ → ℝ} (hβ : Tendsto β atTop atTop)
    (hl : Tendsto (fun n => β n ^ 4 *
      ∫ X, (∫ x in (0:ℝ)..1, (s n X x - deriv f x) ^ 2) ∂sampleLaw f n) atTop (𝓝 0))
    {B : ∀ n : ℕ, (Fin n → ℝ) → Bins} (hm : ∀ n, Measurable fun X => histLoss f X (B n X))
    (hB : ∀ᶠ n in atTop, ∀ X, FreePartition (B n X) ∧
      (∀ e ∈ B n X, e.2 - e.1 ≤ β n / (n:ℝ)^(1/3:ℝ)) ∧
      ∀ C, FreePartition C → (∀ e ∈ C, e.2 - e.1 ≤ β n / (n:ℝ)^(1/3:ℝ)) →
        K X (s n X) (B n X) ≤ K X (s n X) C + τ n) :
    Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) *
      ∫ X, (∫ x in (0:ℝ)..1, (histogram X (B n X) x - f x) ^ 2) ∂sampleLaw f n) atTop
      (𝓝 (sharpC * ∫ x in (0:ℝ)..1, (f x * |deriv f x|)^(2/3:ℝ))) :=
  (slope_sharp_grow h hs (Eventually.of_forall fun _ _ => le_rfl) hi hτ hβ hl hm
    (hB.mono fun _ hn X => ⟨⟨(hn X).1, (hn X).2.1⟩, fun C hC => (hn X).2.2 C hC.1 hC.2⟩)).2

/-- Without a bound on the bins a consistent slope is not enough. The density is 2x. -/
example : ∃ s : ℕ → ℝ → ℝ, (∀ n, MemLp (s n) 2 (volume.restrict (Ioc (0:ℝ) 1))) ∧
    Tendsto (fun n => ∫ x in (0:ℝ)..1, (s n x - 2) ^ 2) atTop (𝓝 0) ∧
    ∀ τ : ℕ → ℝ, Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * τ n) atTop (𝓝 0) → ∀ M : ℝ,
      ∀ᶠ n : ℕ in atTop, ∀ X : Fin n → ℝ, (∀ i, X i ∈ Ico (0:ℝ) 1) → ∀ B, FreePartition B →
        (∀ C, FreePartition C → K X (s n) B ≤ K X (s n) C + τ n) →
          M ≤ (n:ℝ)^(2/3:ℝ) * ∫ x in (0:ℝ)..1, (histogram X B x - 2 * x) ^ 2 := by
  obtain ⟨s, h1, h2, h3⟩ := cap_needed
  refine ⟨s, h1, by simpa only [sqDist, rising_deriv] using h2, fun τ hτ M => ?_⟩
  filter_upwards [h3 τ hτ M] with n hn X hX B hB hmin
  refine hn X hX B ⟨⟨hB, fun e he => ?_⟩, fun C hC => hmin C hC.1⟩
  have := hB.proper e he; linarith

/-- If the tolerance is positive there are such B. -/
example {n : ℕ} (hn : 0 < n) {X : Fin n → ℝ} (hX : ∀ i, X i ∈ Ico (0:ℝ) 1) {s : ℝ → ℝ}
    (hs : MemLp s 2 (volume.restrict (Ioc (0:ℝ) 1))) {τ : ℝ} (hτ : 0 < τ) :
    ∃ B, FreePartition B ∧ ∀ C, FreePartition C → K X s B ≤ K X s C + τ := by
  have hw : ∃ B, FrequencyRule.Short 1 B := ⟨{(0,1)}, ⟨by simp, by simp, by simp, fun t ht => ⟨(0,1), by simp, ht⟩⟩,
    by simp⟩
  obtain ⟨B, hB, h⟩ := exists_slopeFit hn hX hs hτ hw
  refine ⟨B, hB.1, fun C hC => h C ⟨hC, fun e he => ?_⟩⟩
  have := hC.proper e he; linarith

/-- For an increasing density a very steep slope gives the greatest convex minorant. -/
example {f : ℝ → ℝ} (h : H1Density f) {n : ℕ} (hn : 0 < n) {X : Fin n → ℝ}
    (hX : ∀ i, X i ∈ Ico (0:ℝ) 1) (hf : ∀ᵐ x ∂(volume.restrict (Ioc (0:ℝ) 1)), 0 < deriv f x)
    {V : Finset ℝ} (hV : ∀ v ∈ V, v ∈ Icc (0:ℝ) 1) (hV0 : 0 ∈ V) (hV1 : 1 ∈ V)
    (hVX : ∀ i, X i ∈ V) :
    ∃ B, FreePartition B ∧
      ConvexOn ℝ (Icc 0 1) (fun x => ∫ t in (0:ℝ)..x, histogram X B t) ∧
      (∀ x ∈ Icc (0:ℝ) 1, 0 ≤ G X B x) ∧
      (∀ g : ℝ → ℝ, ConvexOn ℝ (Icc 0 1) g →
        (∀ x ∈ Icc (0:ℝ) 1, g x ≤ (∑ i, if X i < x then (1:ℝ) else 0) / n) →
          ∀ x ∈ Ico (0:ℝ) 1, g x ≤ ∫ t in (0:ℝ)..x, histogram X B t) ∧
      ∃ σ₀ : ℝ, ∀ σ C, PartitionOn (· ∈ V) C →
        (∀ A, PartitionOn (· ∈ V) A →
          K X (fun x => σ * deriv f x) C ≤ K X (fun x => σ * deriv f x) A) →
        (σ₀ ≤ σ → ∀ x ∈ Ico (0:ℝ) 1, histogram X C x = histogram X B x) ∧
        (1 ≤ σ → ∫ x in (0:ℝ)..1, (histogram X C x - f x) ^ 2 ≤
          ∫ x in (0:ℝ)..1, (histogram X B x - f x) ^ 2) := by
  obtain ⟨B, hB, H⟩ := steep_limit h hn hX hf hV hV0 hV1 hVX
  exact ⟨B, hB.part, hB.convexOn, hB.below, fun g hg hle x hx => hB.greatest hX hg hle hx, H⟩
end
