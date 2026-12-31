import ShortBins.Pick
import Mathlib.Tactic

/-! # The loss of the choice when it has at most a small multiple of u bins -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace OracleCount.ShortBins
open SharpRisk GeneralPilot FrequencyRule BinNumber CountCurve

variable {f : ℝ → ℝ} {κ : ℝ} {w : ℕ → ℝ}

theorem gap_int (h : H1Density f) {n : ℕ} {v τ r : ℝ} (hv : 0 < v) (hR : 0 < r)
    {c : ∀ k : Numbers v, (Fin n → ℝ) → Fin (k + 1) → ℝ} (hc : Fits v τ c) (k : Numbers v) {b : (Fin n → ℝ) → ℝ}
    (hb : Integrable b (sampleLaw f n)) (hle : ∀ᵐ X ∂sampleLaw f n, b X ≤ los f r c k X - rel f r c k X) :
    ∫ X, b X ∂sampleLaw f n ≤ exc f r c k :=
  integral_mono_ae hb ((los_int h hv hR hc k).sub (rel_int h hv hR hc k)) hle

theorem exc_ge (h : Good f) (hr : InRange κ w) {ρ : ℝ} (hρ : 0 < ρ) : ∀ᶠ n : ℕ in atTop,
    ∀ (τ : ℝ) (c : ∀ k : Numbers (w n), (Fin n → ℝ) → Fin (k + 1) → ℝ), Fits (w n) τ c →
      ∀ k, -ρ ≤ exc f (rr f w n) c k ∧
        -(2*∫ X, rel f (rr f w n) c k X ∂sampleLaw f n) - ρ ≤ exc f (rr f w n) c k := by
  filter_upwards [fits_known h hr hρ, hr.w_pos, h.scale hr] with n ⟨Y, Y0, Yi, Ym, _, Yk⟩ hw ⟨hB, hR⟩ τ c hc k
  have := sampleLaw_prob h.h1 n
  have hi := rel_int h.h1 hw hR hc k
  obtain ⟨i1, i2⟩ := int_aff hi Yi 0 0 (-1)
  obtain ⟨j1, j2⟩ := int_aff hi Yi 0 (-2) (-1)
  have g1 := gap_int h.h1 hw hR hc k i1 (by
    filter_upwards [Yk τ c hc] with X hX
    have := (hX k).gap_ge.1; linarith)
  have g2 := gap_int h.h1 hw hR hc k j1 (by
    filter_upwards [Yk τ c hc] with X hX
    have := (hX k).gap_ge.2; linarith)
  rw [i2] at g1
  rw [j2] at g2
  constructor <;> linarith

theorem exc_near (h : Good f) (hr : InRange κ w) {ρ : ℝ} (hρ : 0 < ρ) : ∃ ε > 0, ∀ᶠ n : ℕ in atTop,
    ∀ (τ : ℝ) (c : ∀ k : Numbers (w n), (Fin n → ℝ) → Fin (k + 1) → ℝ), Fits (w n) τ c → τ ≤ ε*rr f w n →
      ∀ k : Numbers (w n), 1 ≤ (k:ℕ)/bb f w n → (k:ℕ)/bb f w n < 2 →
        4*((k:ℕ)/bb f w n - 1) - ρ ≤ exc f (rr f w n) c k := by
  obtain ⟨θ, hθ, hθ1, hθ2⟩ : ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1/4 ∧ 4*θ ≤ ρ/2 :=
    ⟨min (1/4) (ρ/8), by positivity, min_le_left _ _, by linarith [min_le_right (1/4) (ρ/8)]⟩
  obtain ⟨γ, hγ, hγ1⟩ : ∃ γ : ℝ, 0 < γ ∧ ((2+1/θ)*13+1)*γ ≤ ρ/2 :=
    ⟨ρ/2/((2+1/θ)*13+1), by positivity, by field_simp; rfl⟩
  refine ⟨γ/4, by positivity, ?_⟩
  filter_upwards [near_rel h hr hγ, fits_known h hr hγ, hr.w_pos, h.scale hr]
    with n ⟨Z, Z0, Zi, Zm, Zl⟩ ⟨Y, Y0, Yi, Ym, _, Yk⟩ hw ⟨hB, hR⟩ τ c hc hτ k k1 k2
  have := sampleLaw_prob h.h1 n
  set x := (k:ℕ)/bb f w n
  obtain ⟨i1, i2⟩ := int_aff Zi Yi (4*(x-1) - 4*θ - (2+1/θ)*(9*γ)) (-(2+1/θ)) (-((2+1/θ)*3+1))
  have g := gap_int h.h1 hw hR hc k i1 (by
    filter_upwards [Yk τ c hc, Zl τ c hc hτ] with X h1 h2
    have := (h1 k).gap_near hθ hθ1 k2.le hγ.le (h2 k k1 k2)
    linarith)
  rw [i2] at g
  have a1 := mul_le_mul_of_nonneg_left Zm (show 0 ≤ 2+1/θ by positivity)
  have a2 := mul_le_mul_of_nonneg_left Ym (show 0 ≤ (2+1/θ)*3+1 by positivity)
  linarith

theorem exc_far (h : Good f) (hr : InRange κ w) {ρ : ℝ} (hρ : 0 < ρ) : ∃ δ > 0, ∃ ε > 0, ∀ᶠ n : ℕ in atTop,
    ∀ (τ : ℝ) (c : ∀ k : Numbers (w n), (Fin n → ℝ) → Fin (k + 1) → ℝ), Fits (w n) τ c → τ ≤ ε*rr f w n →
      ∀ k : Numbers (w n), 2 ≤ (k:ℕ)/bb f w n → ((k:ℕ):ℝ) ≤ δ*uu w n →
        2*((k:ℕ)/bb f w n - 4/((k:ℕ)/bb f w n)^2 + (if (k:ℕ)/bb f w n ≤ 3 then 1/4 else 0)) -
          ρ*((k:ℕ)/bb f w n) ≤ exc f (rr f w n) c k := by
  obtain ⟨γ, hγ, hγ1⟩ : ∃ γ : ℝ, 0 < γ ∧ 60*γ ≤ ρ := ⟨ρ/60, by positivity, by linarith⟩
  obtain ⟨δ, hδ, hfar⟩ := far_low h hr hγ
  refine ⟨δ, hδ, γ, hγ, ?_⟩
  filter_upwards [hfar, fits_known h hr hγ, hr.w_pos, h.scale hr]
    with n hfar ⟨Y, Y0, Yi, Ym, Yc, Yk⟩ hw ⟨hB, hR⟩ τ c hc hτ k k1 k2
  have := sampleLaw_prob h.h1 n
  obtain ⟨Z, Z0, Zi, Zm, Zl⟩ := hfar k k1 k2
  set x := (k:ℕ)/bb f w n
  obtain ⟨i1, i2⟩ := int_aff Zi Yi (2*(x - 4/x^2 + (if x ≤ 3 then 1/4 else 0)) -
    4*(γ*x + γ + 3*(γ*(x+1)))) (-4) (-17)
  have hτ' : τ/rr f w n ≤ γ := by rw [div_le_iff₀ hR]; exact hτ
  have g := gap_int h.h1 hw hR hc k i1 (by
    filter_upwards [Yk τ c hc, Yc] with X h1 h2
    obtain ⟨l, l1, l2, l3⟩ := Zl X
    have h3 := rel_le (f := f) (X := X) hw hR hc k l1 l2
    have h4 := h2 l l1
    have := (h1 k).gap_far k1 (t := γ*x + Z X + Y X + γ) (by linarith)
    linarith)
  rw [i2] at g
  have : γ ≤ γ*x/2 := by nlinarith
  have : 60*γ*x ≤ ρ*x := by gcongr
  linarith

/-- **A choice with at most a small multiple of u bins.** -/
theorem central (h : Good f) (hr : InRange κ w) {σ : ℝ} (hσ : 0 < σ) : ∃ δ > 0, ∃ ε > 0,
    ∀ᶠ n : ℕ in atTop, ∃ T : (Fin n → ℝ) → ℝ, (∀ X, 0 ≤ T X) ∧ Integrable T (sampleLaw f n) ∧
      ∫ X, T X ∂sampleLaw f n ≤ σ ∧
      ∀ (τ : ℝ) (c : ∀ k : Numbers (w n), (Fin n → ℝ) → Fin (k + 1) → ℝ) (K : (Fin n → ℝ) → Numbers (w n)),
        Fits (w n) τ c → τ ≤ ε*rr f w n → PerfectChoice f c K → ∀ᵐ X ∂sampleLaw f n,
          ((K X:ℕ):ℝ) ≤ δ*uu w n → los f (rr f w n) c (K X) X ≤ 1 + T X := by
  obtain ⟨θ, hθ, hθ1, hθ2⟩ : ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1/4 ∧ 4*θ ≤ σ/2 :=
    ⟨min (1/4) (σ/8), by positivity, min_le_left _ _, by linarith [min_le_right (1/4) (σ/8)]⟩
  obtain ⟨ρ, hρ, hρ1, hρ2⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1/64 ∧ ((20+1/θ)*26+1)*ρ ≤ σ/2 := by
    refine ⟨min (1/64) (σ/2/((20+1/θ)*26+1)), by positivity, min_le_left _ _, ?_⟩
    have := min_le_right (1/64) (σ/2/((20+1/θ)*26+1))
    rw [le_div_iff₀ (by positivity)] at this; linarith
  obtain ⟨ε₁, hε₁, h1⟩ := exc_near h hr hρ
  obtain ⟨δ, hδ, ε₂, hε₂, h2⟩ := exc_far h hr hρ
  obtain ⟨ε₃, hε₃, h3⟩ := pick h hr hρ
  refine ⟨δ, hδ, min ε₁ (min ε₂ ε₃), by positivity, ?_⟩
  filter_upwards [h1, h2, h3, exc_ge h hr hρ, fits_known h hr hρ, hr.w_pos, h.scale hr]
    with n h1 h2 ⟨T, T0, Ti, Tm, h3⟩ h4 ⟨Y, Y0, Yi, Ym, _, Yk⟩ hw ⟨hB, hR⟩
  have := sampleLaw_prob h.h1 n
  have hA : 0 < 20+1/θ := by positivity
  obtain ⟨i1, i2⟩ := int_aff Ti Yi (4*θ + (20+1/θ)*(18*ρ)) ((20+1/θ)*2) ((20+1/θ)*6+1)
  refine ⟨_, fun X => ?_, i1, ?_, fun τ c K hc hτ hK => ?_⟩
  · have := T0 X; have := Y0 X; positivity
  · rw [i2]
    have a1 := mul_le_mul_of_nonneg_left Tm (show 0 ≤ (20+1/θ)*2 by positivity)
    have a2 := mul_le_mul_of_nonneg_left Ym (show 0 ≤ (20+1/θ)*6+1 by positivity)
    linarith
  · have hτ1 : τ ≤ ε₁*rr f w n := hτ.trans (by gcongr; exact min_le_left _ _)
    have hτ2 : τ ≤ ε₂*rr f w n := hτ.trans (by gcongr; exact (min_le_right _ _).trans (min_le_left _ _))
    have hτ3 : τ ≤ ε₃*rr f w n := hτ.trans (by gcongr; exact (min_le_right _ _).trans (min_le_right _ _))
    filter_upwards [h3 τ c K hc hτ3 hK, Yk τ c hc] with X g1 g2 hKX
    obtain ⟨y, N, B, C, f1, f2, f3, -, -⟩ := g2 (K X)
    have g3 := (h4 τ c hc (K X)).1
    have g4 := h1 τ c hc hτ1 (K X)
    have g5 := fun hx => h2 τ c hc hτ2 (K X) hx hKX
    set x := ((K X:ℕ):ℝ)/bb f w n with hx
    have hx0 : 0 ≤ x := by positivity
    have hY := Y0 X
    have hT := T0 X
    have hρx : 0 ≤ ρ*x := by positivity
    obtain ⟨s1, s2⟩ := select_small (t := T X + ρ) (s := ρ*(1+x)) (m := (exc f (rr f w n) c (K X) + ρ)/2)
      f1 hθ hθ1 (by positivity) (by positivity) (by linarith) (by linarith)
      (fun a b => by have := g4 a b; linarith) (fun a => by have := g5 a; linarith)
    have hx3 : x ≤ 2 + 16*(T X + 3*Y X + 5*ρ) := by
      rcases s2 with s2 | s2
      · linarith
      · have : ρ*x ≤ 1/64*x := by gcongr
        linarith
    have hD : T X + ρ + ρ*(1+x) + 3*(ρ*(x+1)+Y X) ≤ 2*(T X + 3*Y X + 5*ρ) + 8*ρ := by
      have h5 : ρ*x ≤ ρ*(2 + 16*(T X + 3*Y X + 5*ρ)) := by gcongr
      have h6 : ρ*(T X + 3*Y X + 5*ρ) ≤ 1/64*(T X + 3*Y X + 5*ρ) := by gcongr
      linarith
    have h7 := mul_le_mul_of_nonneg_left hD hA.le
    have h8 := (abs_le.mp f3).2
    have h9 := f1.score
    rw [f2]; linarith

end OracleCount.ShortBins
