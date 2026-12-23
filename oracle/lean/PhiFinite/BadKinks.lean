module

public import PhiFinite.Corollary
public import PhiFinite.RoundSum

/-! # The knots that are not good carry little of the kinks

Stage 8, part C, in `oracle/notes/phi-law-finite.md`, 9.3 and section 6. -/

open MeasureTheory Set Filter
open scoped ENNReal
@[expose] public section
noncomputable section
namespace OracleCount.PhiFinite
open SharpRisk MeshExcess
variable {δ e ρ σ U Y : ℝ} {g : ℕ → ℝ} {M : ℕ}

theorem good_mono {δ ρ ρ' σ σ' U U' Y Y' : ℝ} (h1 : ρ' ≤ ρ) (h2 : σ' ≤ σ) (h3 : U ≤ U')
    (h4 : Y ≤ Y') {g : ℕ → ℝ} {i p j : ℕ} (h : GoodKnot δ ρ σ U Y g i p j) :
    GoodKnot δ ρ' σ' U' Y' g i p j := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := h
  have h5 : Y * √δ ≤ Y' * √δ := by gcongr
  exact ⟨h1.trans a1, h1.trans a2, a3.trans h4, a4.trans h5, a5.trans h5, h2.trans a6, a7.trans h3⟩

theorem kink_abs (hδ : 0 < δ) (g : ℕ → ℝ) (i p j : ℕ) :
    |kink δ g i p j| = |MeshExcess.slope g p j - MeshExcess.slope g i p| / √δ := by
  rw [kink, abs_div, abs_of_pos (Real.sqrt_pos.2 hδ)]

/-- A large kink has long bins. -/
theorem kink_len (hδ : 0 < δ) (he : 0 < e) (he1 : e ≤ 1) {b : ℕ → ℝ} (hb : Site b) {i p j : ℕ}
    (h1 : Next (pts (finCost δ e b g) M) i p) (h2 : Next (pts (finCost δ e b g) M) p j) :
    |kink δ g i p j| ≤ 3/2 * (δ * ((j:ℝ) - i)) := by
  have := kink_real hδ he he1 hb g h1 h2
  rw [kink, sub_div]
  linarith

/-- The knots with a small kink and long bins, for one path. -/
theorem kinkSum_small (hδ : 0 < δ) (hρ : 0 < ρ) (hσ : 0 ≤ σ) {P : Finset ℕ} (hP : ∀ p ∈ P, p ≤ M) :
    kinkSum δ g P (fun i p j => ρ ≤ δ * ((j:ℝ) - p) ∧ |kink δ g i p j| ≤ σ) ≤
      (δ * M / ρ + 1) * σ := by
  classical
  let R := P.filter fun p => ∃ j, Next P p j ∧ ρ ≤ δ * ((j:ℝ) - p)
  have h1 : (R.card:ℝ) ≤ δ*M/ρ + 1 := by
    refine spaced_card (δ := δ) (x := 0) hρ (by positivity) (fun p hp => ?_) fun p hp q hq hpq => ?_
    · have : (p:ℝ) ≤ M := by exact_mod_cast hP p (Finset.mem_filter.1 hp).1
      exact ⟨by positivity, by rw [zero_add]; gcongr⟩
    · obtain ⟨-, j, h1, h2⟩ := Finset.mem_filter.1 hp
      exact spaced_right hδ (Finset.mem_filter.1 hq).1 h1 h2 hpq
  refine (kinkSum_card (A := R) hσ fun i p j h2 h3 h => ?_).trans (by gcongr)
  rw [← kink_abs hδ]
  exact ⟨Finset.mem_filter.2 ⟨h2.2.1, j, h3, h.1⟩, h.2⟩

/-- One path. -/
theorem kinkSum_bad (hδ : 0 < δ) (he : 0 < e) (he1 : e ≤ 1) {b : ℕ → ℝ} (hb : Site b) {ρ₀ : ℝ}
    (hρ : 0 < ρ) (hρ₀ : ρ ≤ ρ₀) (hσ : 0 < σ) (hU : 0 < U) (hY : 2*U/3 ≤ Y) :
    kinkSum δ g (pts (finCost δ e b g) M) (fun i p j => ¬ GoodKnot δ ρ σ U Y g i p j) ≤
      shortKink δ ρ₀ g (pts (finCost δ e b g) M) + (1400/(2*U/3)^2 * opt (finCost δ e b g) M +
        (δ * M / ρ + 1) * σ) := by
  have hr : 0 < √δ := Real.sqrt_pos.2 hδ
  refine (kinkSum_or (Q₁ := fun i p j => δ * ((p:ℝ) - i) < ρ₀ ∨ δ * ((j:ℝ) - p) < ρ₀)
    (Q₂ := fun i p j => (2*U/3 < δ * ((j:ℝ) - i) ∨ 2*U/3 * √δ < |MeshExcess.slope g i p| ∨
      2*U/3 * √δ < |MeshExcess.slope g p j|) ∨
      ρ ≤ δ * ((j:ℝ) - p) ∧ |kink δ g i p j| ≤ σ) fun i p j h1 h2 h => ?_).trans
    (add_le_add le_rfl ((kinkSum_or fun _ _ _ _ _ h => h).trans (add_le_add
      (kink_steep hδ he he1 (by positivity) hb g M)
      (kinkSum_small hδ hρ hσ.le fun p hp => pts_le hp))))
  by_contra hn
  simp only [not_or, not_and, not_lt, not_le] at hn
  obtain ⟨⟨k1, k2⟩, ⟨k3, k4, k5⟩, k6⟩ := hn
  have hY' : 2*U/3 * √δ ≤ Y * √δ := by gcongr
  have := kink_len hδ he he1 hb h1 h2
  exact h ⟨hρ₀.trans k1, hρ₀.trans k2, k3.trans hY, k4.trans hY', k5.trans hY',
    (k6 (hρ₀.trans k2)).le, by linarith⟩

theorem bad_kinks : ∀ e ζ : ℝ, 0 < e → e ≤ 1 → 0 < ζ → ∃ U₀ ρ₀ : ℝ, 0 < U₀ ∧ 0 < ρ₀ ∧
    ∀ U ρ : ℝ, U₀ ≤ U → 0 < ρ → ρ ≤ ρ₀ → ∃ σ₀ Y₀ δ₀ : ℝ, 0 < σ₀ ∧ 0 < Y₀ ∧ 0 < δ₀ ∧
    ∀ σ Y : ℝ, 0 < σ → σ ≤ σ₀ → Y₀ ≤ Y →
    ∀ (δ : ℝ) (M : ℕ) (S : Set ℕ), 0 < δ → δ ≤ δ₀ → Even M → 1 ≤ δ*M → (∀ k ∈ S, Odd k) →
      ∫⁻ g, ENNReal.ofReal (kinkSum δ g (chain δ e S M g)
        fun i p j => ¬ GoodKnot δ ρ σ U Y g i p j) ∂gaussLaw ≤ ENNReal.ofReal (ζ * (δ*M)) := by
  intro e ζ he he1 hζ
  obtain ⟨ρ₀, δ₁, hρ₀, hδ₁, hsh⟩ := short_kinks_rare e (ζ/4) he he1 (by positivity)
  refine ⟨1 + 50400/ζ, ρ₀, by positivity, hρ₀, fun U ρ hU hρ hρ' => ?_⟩
  have hq : 0 < 50400/ζ := by positivity
  have hU1 : 1 ≤ U := by linarith
  have hU0 : 0 < U := by linarith
  have hUs : 1400/(2*U/3)^2*4 ≤ ζ/4 := by
    have h1 : 50400/ζ ≤ U^2 := by nlinarith
    rw [div_le_iff₀ hζ] at h1
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
  refine ⟨ζ/4/(1/ρ + 1), 2*U/3, min δ₁ (1/8), by positivity, by positivity, by positivity,
    fun σ Y hσ hσ' hY δ M S hδ hδ' hM hl hS => ?_⟩
  have hsite (g : ℕ → ℝ) : Site (wall δ e S M g) := wall_site hδ he hS M g
  rw [le_div_iff₀ (by positivity)] at hσ'
  have hσl : (δ*M/ρ + 1) * σ ≤ ζ/4*(δ*M) := by
    calc (δ*M/ρ + 1) * σ ≤ (δ*M/ρ + δ*M) * σ := by gcongr
      _ = σ * (1/ρ+1) * (δ*M) := by ring
      _ ≤ _ := by gcongr
  have h0 : 0 < δ*(M:ℝ) := by linarith
  calc _ ≤ ∫⁻ g, (ENNReal.ofReal (shortKink δ ρ₀ g (pts (finCost δ e (wall δ e S M g) g) M)) +
          (ENNReal.ofReal (1400/(2*U/3)^2) *
            ENNReal.ofReal (opt (finCost δ e (wall δ e S M g) g) M) +
          ENNReal.ofReal (ζ/4*(δ*M)))) ∂gaussLaw := by
        refine lintegral_mono fun g => ?_
        refine (ENNReal.ofReal_le_ofReal (kinkSum_bad hδ he he1 (hsite g) hρ hρ' hσ hU0
          hY)).trans ?_
        rw [← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_add_le.trans (add_le_add le_rfl (ENNReal.ofReal_add_le.trans
          (add_le_add le_rfl (ENNReal.ofReal_le_ofReal hσl))))
    _ = ∫⁻ g, ENNReal.ofReal (shortKink δ ρ₀ g (pts (finCost δ e (wall δ e S M g) g) M))
            ∂gaussLaw +
          (ENNReal.ofReal (1400/(2*U/3)^2) *
            ∫⁻ g, ENNReal.ofReal (opt (finCost δ e (wall δ e S M g) g) M) ∂gaussLaw +
          ENNReal.ofReal (ζ/4*(δ*M))) := by
        rw [lintegral_add_left (shortKink_measurable δ e ρ₀ S M).ennreal_ofReal,
          lintegral_add_right _ measurable_const,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const, measure_univ, mul_one]
    _ ≤ ENNReal.ofReal (ζ/4*(δ*M)) + (ENNReal.ofReal (1400/(2*U/3)^2) *
          ENNReal.ofReal (4*(δ*M)) + ENNReal.ofReal (ζ/4*(δ*M))) :=
        add_le_add (hsh δ M S hδ (hδ'.trans (min_le_left _ _)) hM hl hS) (add_le_add
          (mul_le_mul_right (mean_price hδ (hδ'.trans (min_le_right _ _)) he he1 hM hl
            (b := fun g => wall δ e S M g) hsite) _) le_rfl)
    _ = ENNReal.ofReal (ζ/4*(δ*M) + (1400/(2*U/3)^2*(4*(δ*M)) + ζ/4*(δ*M))) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
          (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by nlinarith [mul_le_mul_of_nonneg_right hUs h0.le])

end OracleCount.PhiFinite
