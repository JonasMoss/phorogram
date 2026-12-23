import SharpCount

/-! Audit of the contents law and of the parts of the sharp count.
Run with `lake env lean oracle/lean/SharpCountCheck.lean`. -/

open MeasureTheory ProbabilityTheory Set Filter
open OracleCount OracleCount.SharpCount OracleCount.GeneralPilot OracleCount.SharpRisk
open scoped Topology
universe w

#print axioms OracleCount.SharpCount.unit_tube
#print axioms OracleCount.SharpCount.unit_robust
#print axioms OracleCount.SharpCount.unit_small
#print axioms OracleCount.SharpCount.window_ups
#print axioms OracleCount.SharpCount.region_loss
#print axioms OracleCount.SharpCount.ups_lower
#print axioms OracleCount.SharpCount.completed_borel
#print axioms OracleCount.SharpCount.deficit
#print axioms OracleCount.SharpCount.contents_law
#print axioms OracleCount.SharpCount.rigidity
#print axioms OracleCount.SharpCount.exists_tubeDensity
#print axioms OracleCount.SharpCount.tiltRisk_scale
#print axioms OracleCount.SharpCount.sample_tube
#print axioms OracleCount.SharpCount.sample_robust
#print axioms OracleCount.SharpCount.sample_small
#print axioms OracleCount.SharpCount.few_windows
#print axioms OracleCount.SharpCount.thin_flat
#print axioms OracleCount.SharpCount.thin_cover
#print axioms OracleCount.SharpCount.flat_region
#print axioms OracleCount.SharpCount.exists_regions
#print axioms OracleCount.SharpCount.inner_step
#print axioms OracleCount.SharpCount.perturbed_compare
#print axioms OracleCount.SharpCount.tilt_limit
#print axioms OracleCount.SharpCount.oracle_contents
#print axioms OracleCount.SharpCount.cv_contents
#print axioms OracleCount.SharpCount.data_driven_contents
#print axioms OracleCount.SharpCount.tube_limit
#print axioms OracleCount.SharpCount.exists_kappa
#print axioms OracleCount.SharpCount.ups_limit
#print axioms OracleCount.SharpCount.sharp_count
#print axioms OracleCount.SharpCount.sharp_count_mean
#print axioms OracleCount.SharpCount.oracle_sharp_count
#print axioms OracleCount.SharpCount.cv_sharp_count
#print axioms OracleCount.SharpCount.oracle_sharp_count_mean
#print axioms OracleCount.SharpCount.cv_sharp_count_mean
#print axioms OracleCount.SharpCount.data_driven_count

/-! The statements, as fixed before the proofs. -/

variable {n : ℕ} {f : ℝ → ℝ}

example {δ ν : ℝ} (hδ : 0 < δ) (hν : 0 < ν) : ∃ a₀ : ℝ, 0 < a₀ ∧
    ∀ a : ℝ, 0 < a → a ≤ a₀ → ∃ ε₀ : ℝ, 0 < ε₀ ∧
    ∀ {Ω : Type w} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {ε : ℝ}
      {τ : Ω → Finset ℝ}, MeshLaws P ε τ → ε < ε₀ →
    ∃ G : Set Ω, MeasurableSet G ∧ P.real Gᶜ ≤ ν ∧ ∀ ω ∈ G, ∀ u, HasEnergyOn u 0 1 1 →
      |ε * unitUps ε 0 (τ ω) u univ -
        ∫ s in (0:ℝ)..1, tri a (preState ε (τ ω) s - u s)| ≤ δ :=
  unit_tube hδ hν

example {δ ν : ℝ} (hδ : 0 < δ) (hν : 0 < ν) : ∃ β₀ ε₀ : ℝ, 0 < β₀ ∧ 0 < ε₀ ∧
    ∀ β : ℝ, 0 < β → β ≤ β₀ →
    ∀ {Ω : Type w} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {ε : ℝ}
      {τ : Ω → Finset ℝ}, MeshLaws P ε τ → ε < ε₀ →
    ∃ G : Set Ω, MeasurableSet G ∧ P.real Gᶜ ≤ ν ∧ ∀ ω ∈ G, ∀ u, HasEnergyOn u 0 1 1 →
      ε * ((unitUps ε 0 (τ ω) u univ : ℝ) - unitUps ε β (τ ω) u univ) ≤ δ :=
  unit_robust hδ hν

example {δ ν : ℝ} (hδ : 0 < δ) (hν : 0 < ν) : ∃ δ₀ ε₀ : ℝ, 0 < δ₀ ∧ 0 < ε₀ ∧
    ∀ {Ω : Type w} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {ε : ℝ}
      {τ : Ω → Finset ℝ}, MeshLaws P ε τ → ε < ε₀ →
    ∀ D : Set ℝ, MeasurableSet D → Weight (ind D) → volume.real (D ∩ Ico 0 1) ≤ δ₀ →
    ∃ G : Set Ω, MeasurableSet G ∧ P.real Gᶜ ≤ ν ∧ ∀ ω ∈ G, ∀ u, HasEnergyOn u 0 1 1 →
      ε * (unitUps ε 0 (τ ω) u D : ℝ) ≤ δ :=
  unit_small hδ hν

example : ∃ C : ℝ, 0 < C ∧ ∀ (f g : ℝ → ℝ), Dens f g → ∀ (n : ℕ) (T : ℝ), 2 ≤ T →
    (n:ℝ) = T^3 → ∀ s b A : ℝ, 0 ≤ s → 1/T^2 ≤ b → b ≤ T/2 → s + b ≤ T → 1 ≤ A →
    ∃ Q V : (Fin n → ℝ) → ℝ, (∀ X, 0 ≤ Q X ∧ 0 ≤ V X) ∧
      Integrable (fun X => Q X ^ 4) (iidLaw (densLaw f) n) ∧
      (∫ X, Q X ^ 4 ∂iidLaw (densLaw f) n) ≤ C ∧ Integrable V (iidLaw (densLaw f) n) ∧
      (∫ X, V X ∂iidLaw (densLaw f) n) ≤ C ∧
      ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ B, FreePartition B → ∀ E : ℝ,
        HasEnergyOn (timeCurve f X B T) (s/T) ((s+b)/T) E →
        (ups X B {x | T * prim f x ∈ Ioc s (s+b)} : ℝ) ≤
          T * √b * ((if E ≤ 1 then Q X else C * A * E) + V X / A^2) :=
  window_ups

example (h : H1Density f) {Z : Set ℝ} (hZ : ∃ s : Finset (ℝ × ℝ),
      Z = ⋃ p ∈ s, Icc p.1 p.2) (hZ' : Z ⊆ Icc 0 1) {ς : ℝ} (hς : 0 < ς) :
    ∀ᶠ n : ℕ in atTop, ∃ R : (Fin n → ℝ) → ℝ, (∀ X, 0 ≤ R X) ∧ Integrable R (sampleLaw f n) ∧
      (∫ X, R X ∂sampleLaw f n) ≤
        (n:ℝ)^(1/3:ℝ) * (sharpC * (∫ x in Z, (f x * |deriv f x|)^(2/3:ℝ)) + ς) ∧
      ∀ᵐ X ∂sampleLaw f n, ∀ B e, Excess f X B e →
        (n:ℝ) * (∫ x in Z, (histogram X B x - f x)^2) ≤ R X + e * (n:ℝ)^(1/3:ℝ) :=
  region_loss h hZ hZ' hς

example (h : H1Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) :
    ∃ c : ℝ, 0 < c ∧ WHP f fun n X => ∀ B, Excess f X B c →
      c * (n:ℝ)^(2/3:ℝ) ≤ ups X B univ :=
  ups_lower h hne

example (h : H1Density f) {k : ℕ} (hk : 1 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    WHP f fun n X => ∀ B C, Excess f X B 1 → FreePartition C →
      (∀ x ∈ Ico (0:ℝ) 1, histogram X C x = histogram X B x) → occupied X C = ups X B univ →
      |(sizeCount X C k : ℝ) - borelMass k * occupied X C| ≤ ε * (n:ℝ)^(2/3:ℝ) :=
  completed_borel h hk hε

example (h : H1Density f) {g : ∀ n : ℕ, (Fin n → ℝ) → ℝ → ℝ} (hg : CloseP f g)
    (hs : SlopeClose f g) {τ : ℕ → ℝ} (h0 : ∀ n, 0 ≤ τ n)
    (hτ : Tendsto (fun n : ℕ => (n:ℝ)^(7/3:ℝ) * τ n) atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    WHP f fun n X => ∀ B, PilotNear (g n X) X B (τ n) →
      (ups X B univ : ℝ) ≤ occupied X B + ε * (n:ℝ)^(2/3:ℝ) :=
  deficit h hg hs h0 hτ hε

example (h : H1Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1)
    {g : ∀ n : ℕ, (Fin n → ℝ) → ℝ → ℝ} (hg : CloseP f g) (hs : SlopeClose f g)
    {τ : ℕ → ℝ} (h0 : ∀ n, 0 ≤ τ n)
    (hτ : Tendsto (fun n : ℕ => (n:ℝ)^(7/3:ℝ) * τ n) atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    WHP f fun n X => ∀ B, PilotNear (g n X) X B (τ n) → 0 < occupied X B ∧
      Summable (fun k : ℕ => |(sizeCount X B (k+1) : ℝ) / occupied X B - borelMass (k+1)|) ∧
      ∑' k : ℕ, |(sizeCount X B (k+1) : ℝ) / occupied X B - borelMass (k+1)| ≤ ε :=
  contents_law h hne hg hs h0 hτ hε

example {a ϑ : ℝ} (ha : 0 < a) (hϑ : 0 < ϑ) : ∃ η L δ₀ : ℝ, 0 < η ∧ 0 < L ∧ 0 < δ₀ ∧
    ∀ (δ : ℝ) (m : ℕ), 0 < δ → δ ≤ δ₀ → L ≤ m*δ →
      2 * modelRisk 1 1 δ m - tiltRisk a 1 1 δ η m - tiltRisk a 1 1 δ (-η) m ≤
        ϑ * η * (m*δ) :=
  rigidity ha hϑ

example {a : ℝ} (ha : 0 < a) : ∃ ω : ℝ, 0 ≤ ω ∧ ω ≤ 1/a ∧
    ∀ ϑ : ℝ, 0 < ϑ → ∃ η L δ₀ : ℝ, 0 < η ∧ 0 < L ∧ 0 < δ₀ ∧
    ∀ (δ : ℝ) (m : ℕ), 0 < δ → δ ≤ δ₀ → L ≤ m*δ →
      |(tiltRisk a 1 1 δ η m - modelRisk 1 1 δ m) / η - ω * (m*δ)| ≤ ϑ * (m*δ) ∧
      |(modelRisk 1 1 δ m - tiltRisk a 1 1 δ (-η) m) / η - ω * (m*δ)| ≤ ϑ * (m*δ) :=
  exists_tubeDensity ha

example {a a₁ b t : ℝ} (hb : 0 < b) (ht : 0 < t) (h1 : b*t^3 = a₁^2) (ha₁ : 0 < a₁)
    (δ η : ℝ) (m : ℕ) : tiltRisk a a₁ b δ η m =
      b * tiltRisk (a * (t^2/a₁)) 1 1 (t*δ) (η * (t/a₁)) m :=
  tiltRisk_scale hb ht h1 ha₁ δ η m

example : ∃ κ : ℝ, 0 < κ ∧ Tendsto tubeDensity (𝓝[>] 0) (𝓝 κ) :=
  exists_kappa

example (h : H1Density f) {g : ∀ n : ℕ, (Fin n → ℝ) → ℝ → ℝ} (hg : CloseP f g)
    (hs : SlopeClose f g) {τ : ℕ → ℝ} (h0 : ∀ n, 0 ≤ τ n)
    (hτ : Tendsto (fun n : ℕ => (n:ℝ)^(7/3:ℝ) * τ n) atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    WHP f fun n X => ∀ B, PilotNear (g n X) X B (τ n) →
      |(occupied X B : ℝ) / (n:ℝ)^(2/3:ℝ) -
        countC * ∫ x in (0:ℝ)..1, (f x * |deriv f x|)^(1/3:ℝ)| ≤ ε :=
  sharp_count h hg hs h0 hτ hε

example (h : H1Density f) {g : ∀ n : ℕ, (Fin n → ℝ) → ℝ → ℝ}
    (hg : PilotRisk f g) (hs : SlopeClose f g) {τ : ℕ → ℝ} (h0 : ∀ n, 0 ≤ τ n)
    (hτ : Tendsto (fun n : ℕ => (n:ℝ)^(7/3:ℝ) * τ n) atTop (𝓝 0)) :
    ∃ R : ∀ n : ℕ, (Fin n → ℝ) → ℝ, (∀ᶠ n in atTop, Integrable (R n) (sampleLaw f n)) ∧
      Tendsto (fun n => ∫ X, R n X ∂sampleLaw f n) atTop (𝓝 0) ∧
      ∀ᶠ n : ℕ in atTop, ∀ᵐ X ∂sampleLaw f n, ∀ B, PilotNear (g n X) X B (τ n) →
        |(occupied X B : ℝ) / (n:ℝ)^(2/3:ℝ) -
          countC * ∫ x in (0:ℝ)..1, (f x * |deriv f x|)^(1/3:ℝ)| ≤ R n X :=
  sharp_count_mean h hg hs h0 hτ

example : 0 < countC := countC_pos
