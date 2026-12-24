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
#print axioms sin_parseval
#print axioms lowSlope_tendsto
#print axioms midEnergy_error
#print axioms slope_compare_low
#print axioms data_cap_fits
#print axioms data_cap
#print axioms dataWidth_small
#print axioms spline_data_cap
#print axioms cosSlope_consistent
#print axioms adaptive_sharp
#print axioms guarded_sharp
#print axioms exists_measurable_fit
#print axioms guarded_rule
#print axioms data_cap_fits_on
#print axioms Rich.grid
#print axioms fit_prob
#print axioms level_consistent
#print axioms level_program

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

/-! The bound from the data, with the definitions written out. -/

/-- √2 cos πkx, for k ≥ 1. -/
def φ (k : ℕ) (x : ℝ) : ℝ := √2 * Real.cos (Real.pi * k * x)

/-- The mean of φ k over the sample. -/
def c {n : ℕ} (X : Fin n → ℝ) (k : ℕ) : ℝ := (∑ i, φ k (X i)) / n

/-- The number of frequencies of the pilot. -/
def lo (n : ℕ) : ℕ := Nat.sqrt ⌊(n:ℝ)^(1/3:ℝ)⌋₊

/-- The slope of the cosine series estimate. -/
def cosineSlope {n : ℕ} (X : Fin n → ℝ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 (lo n), -(Real.pi * k) * c X k * (√2 * Real.sin (Real.pi * k * x))

/-- The mean over the pairs i ≠ j of Σ (πk)² φ_k(X_i) φ_k(X_j), k from lo n + 1 to n^{1/3}. -/
def energy {n : ℕ} (X : Fin n → ℝ) : ℝ :=
  (∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag, ∑ k ∈ Finset.Ioc (lo n) ⌊(n:ℝ)^(1/3:ℝ)⌋₊,
    (Real.pi * k) ^ 2 * (φ k (X p.1) * φ k (X p.2))) / (n * (n - 1))

def score {n : ℕ} (X : Fin n → ℝ) (s : ℝ → ℝ) : ℝ :=
  (∫ x in (0:ℝ)..1, (s x - cosineSlope X x) ^ 2) + max (energy X) 0 + 1 / √((n:ℝ)^(1/3:ℝ))

/-- The bound on the bins. -/
def width {n : ℕ} (a : ℝ) (X : Fin n → ℝ) (s : ℝ → ℝ) : ℝ :=
  a * 2 ^ Nat.log 2 ⌊score X s ^ (-(1/8):ℝ)⌋₊ * (1 / (n:ℝ)^(1/3:ℝ))

theorem phi_eq {k : ℕ} (hk : 0 < k) : FrequencyRule.cosB k = φ k := by
  funext x; simp [FrequencyRule.cosB, φ, hk.ne']

theorem slope_eq {n : ℕ} (X : Fin n → ℝ) : cosSlope (lowFreq n) X = cosineSlope X := by
  funext x
  rw [cosSlope, sinePoly, cosineSlope]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [empCoef, phi_eq (Finset.mem_Icc.mp hk).1]; rfl

theorem energy_eq {n : ℕ} (X : Fin n → ℝ) :
    midEnergy (lowFreq n) ⌊FrequencyRule.cbrt n⌋₊ X = energy X := by
  rw [midEnergy, pairMean, energy]
  congr 1
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun k hk => ?_
  rw [phi_eq (by have := (Finset.mem_Ioc.mp hk).1; omega)]

theorem width_eq {n : ℕ} (a : ℝ) (X : Fin n → ℝ) (s : ℝ → ℝ) : dataWidth a X s = width a X s := by
  have : capScore X s = score X s := by rw [capScore, slope_eq, energy_eq]; rfl
  rw [dataWidth, capLevel, this]; rfl

/-- **Any consistent slope, with the bound computed from the sample.** -/
example {a : ℝ} (ha : 1 ≤ a) {f : ℝ → ℝ} (h : H1Density f) {s : ∀ n : ℕ, (Fin n → ℝ) → ℝ → ℝ}
    (hs : ∀ n X, MemLp (s n X) 2 (volume.restrict (Ioc (0:ℝ) 1)))
    (hi : ∀ᶠ n in atTop, Integrable
      (fun X => ∫ x in (0:ℝ)..1, (s n X x - deriv f x) ^ 2) (sampleLaw f n))
    (hl : Tendsto (fun n => ∫ X, (∫ x in (0:ℝ)..1, (s n X x - deriv f x) ^ 2) ∂sampleLaw f n)
      atTop (𝓝 0))
    {τ : ℕ → ℝ} (hτ : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * τ n) atTop (𝓝 0))
    {B : ∀ n : ℕ, (Fin n → ℝ) → Bins} (hm : ∀ n, Measurable fun X => histLoss f X (B n X))
    (hB : ∀ᶠ n in atTop, ∀ X, FreePartition (B n X) ∧
      (∀ e ∈ B n X, e.2 - e.1 ≤ width a X (s n X)) ∧
      ∀ C, FreePartition C → (∀ e ∈ C, e.2 - e.1 ≤ width a X (s n X)) →
        K X (s n X) (B n X) ≤ K X (s n X) C + τ n) :
    Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) *
      ∫ X, (∫ x in (0:ℝ)..1, (histogram X (B n X) x - f x) ^ 2) ∂sampleLaw f n) atTop
      (𝓝 (sharpC * ∫ x in (0:ℝ)..1, (f x * |deriv f x|)^(2/3:ℝ))) := by
  refine (data_cap ha h hs (Eventually.of_forall fun _ _ => le_rfl) hi hl hτ hm ?_).2
  refine hB.mono fun n hn => ae_of_all _ fun X => ?_
  rw [width_eq]
  exact ⟨⟨(hn X).1, (hn X).2.1⟩, fun C hC => (hn X).2.2 C hC.1 hC.2⟩

/-- **One rule for all densities.** -/
example {a : ℝ} (ha : 1 ≤ a) {τ : ℕ → ℝ} (hτ0 : ∀ n, 0 < τ n)
    (hτ : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * τ n) atTop (𝓝 0)) :
    ∃ B : ∀ n : ℕ, (Fin n → ℝ) → Bins,
      (∀ n, 1 ≤ n → ∀ X : Fin n → ℝ, (∀ i, X i ∈ Ico (0:ℝ) 1) →
        FreePartition (B n X) ∧ (∀ e ∈ B n X, e.2 - e.1 ≤ width a X (cosineSlope X)) ∧
        ∀ C, FreePartition C → (∀ e ∈ C, e.2 - e.1 ≤ width a X (cosineSlope X)) →
          K X (cosineSlope X) (B n X) ≤ K X (cosineSlope X) C + τ n) ∧
      ∀ f : ℝ → ℝ, H1Density f →
        (∀ᶠ n : ℕ in atTop, Integrable (fun X => histLoss f X (B n X)) (sampleLaw f n)) ∧
        Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) *
          ∫ X, (∫ x in (0:ℝ)..1, (histogram X (B n X) x - f x) ^ 2) ∂sampleLaw f n) atTop
          (𝓝 (sharpC * ∫ x in (0:ℝ)..1, (f x * |deriv f x|)^(2/3:ℝ))) := by
  obtain ⟨B, h1, h2⟩ := adaptive_sharp ha hτ0 hτ
  refine ⟨B, fun n hn X hX => ?_, fun f h => ⟨(h2 f h).2.1, (h2 f h).2.2⟩⟩
  have := h1 n hn X hX
  rw [slope_eq, width_eq] at this
  exact ⟨this.1.1, this.1.2, fun C hC hC' => this.2 C ⟨hC, hC'⟩⟩

/-- **The cosine rule of the program** `sim/slope/duel/string_rule.cpp`. a_k and b_k are the sums of
φ_k and φ_k² over the sample. The number m of frequencies minimizes
∑_{k ≤ m} (1/n - (a_k² - b_k)/(n(n-1))) over 1 ≤ m ≤ n^{1/3}, and the slope is that of the series
1 + ∑_{k ≤ m} (a_k/n) φ_k. The ends of the bins are i/2^b. The infimum is over all partitions. -/
example {f : ℝ → ℝ} (h : H1Density f) {a : ℝ} (ha : 1 ≤ a) {b : ℕ → ℕ}
    (hG : Tendsto (fun n : ℕ => ((2 ^ b n : ℕ):ℝ) / (n:ℝ)^(1/3:ℝ)) atTop atTop)
    {m : ∀ n : ℕ, (Fin n → ℝ) → ℕ}
    (hm : ∀ᶠ n : ℕ in atTop, ∀ᵐ X ∂sampleLaw f n,
      let crit (j : ℕ) : ℝ := ∑ k ∈ Finset.Icc 1 j,
        (1/(n:ℝ) - ((∑ i, φ k (X i))^2 - ∑ i, φ k (X i)^2) / ((n:ℝ) * (n - 1)))
      (1 ≤ m n X ∧ (m n X : ℝ) ≤ (n:ℝ)^(1/3:ℝ)) ∧
        ∀ j : ℕ, 1 ≤ j → (j:ℝ) ≤ (n:ℝ)^(1/3:ℝ) → crit (m n X) ≤ crit j)
    {B : ∀ n : ℕ, (Fin n → ℝ) → Bins}
    (hB : ∀ᶠ n : ℕ in atTop, ∀ᵐ X ∂sampleLaw f n,
      let s (x : ℝ) : ℝ := ∑ k ∈ Finset.Icc 1 (m n X),
        (∑ i, φ k (X i)) / n * (-(√2 * (Real.pi * k) * Real.sin (Real.pi * k * x)))
      let ok (A : Bins) : Prop := FreePartition A ∧ (∀ e ∈ A, OnGrid (2 ^ b n) e.1 ∧
        OnGrid (2 ^ b n) e.2) ∧ ∀ e ∈ A, e.2 - e.1 ≤ width a X s
      ok (B n X) ∧ ∀ C, ok C → K X s (B n X) ≤ K X s C) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n : ℕ => (sampleLaw f n).real {X | η < (n:ℝ)^(2/3:ℝ) *
      ((∫ x in (0:ℝ)..1, (histogram X (B n X) x - f x)^2) -
        ⨅ C : {C : Bins // FreePartition C}, ∫ x in (0:ℝ)..1, (histogram X C.1 x - f x)^2)})
      atTop (𝓝 0) := by
  have hf (n j : ℕ) : (j:ℝ) ≤ (n:ℝ)^(1/3:ℝ) ↔ j ≤ ⌊FrequencyRule.cbrt n⌋₊ :=
    (Nat.le_floor_iff (Real.rpow_nonneg (Nat.cast_nonneg n) _)).symm
  have hc (n : ℕ) (X : Fin n → ℝ) (j : ℕ) : ∑ k ∈ Finset.Icc 1 j,
      (1/(n:ℝ) - ((∑ i, φ k (X i))^2 - ∑ i, φ k (X i)^2) / ((n:ℝ) * (n - 1))) =
      levelCrit j X := by
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [coefSq, pairMean, phi_eq (Finset.mem_Icc.mp hk).1]
    congr 2
    rw [sq, Finset.sum_mul_sum, ← Finset.sum_product',
      ← Finset.diag_union_offDiag, Finset.sum_union (Finset.disjoint_diag_offDiag _),
      Finset.sum_diag]
    simp [sq]
  have hs (n m : ℕ) (X : Fin n → ℝ) : (fun x => ∑ k ∈ Finset.Icc 1 m,
      (∑ i, φ k (X i)) / n * (-(√2 * (Real.pi * k) * Real.sin (Real.pi * k * x)))) =
      cosSlope m X := by
    funext x
    rw [cosSlope, sinePoly]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [empCoef, phi_eq (Finset.mem_Icc.mp hk).1, FrequencyRule.sinB]; ring
  refine level_program h ha hG (m := m) (hm.mono fun n hn => ?_) (τ := fun _ => 0) (by simp)
    (hB.mono fun n hn => ?_) hη
  · filter_upwards [hn] with X hX
    simp only [hc, hf] at hX
    exact ⟨hX.1.2, hX.2⟩
  · filter_upwards [hn] with X hX
    simp only [hs, ← width_eq] at hX
    refine ⟨⟨hX.1.1, hX.1.2.2⟩, fun C hC hC' => ?_⟩
    rw [add_zero]
    exact hX.2 C ⟨hC'.1, hC.knots, hC'.2⟩
end
