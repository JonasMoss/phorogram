module

public import FreeCuts.ToUniform

/-!
# From one flat to all flats

The expected numbers of free cuts on the flats add up. Many short flats give more than one long
flat of the same total length, since `∑ √ℓ ≥ (∑ ℓ) / √(max ℓ)`.
-/

open MeasureTheory Set
open scoped Classical ENNReal
noncomputable section
@[expose] public section
namespace FreeCuts

variable {n : ℕ} {f : ℝ → ℝ}

/-- The free places of a flat, counted only if the sample is good at both ends. -/
def goodMeetings (τ : ℝ) (I : ℝ × ℝ) (U : Fin n → ℝ) : ℕ :=
  if Good τ U I.1 ∧ Good τ U I.2 then meetings U I.1 I.2 else 0

theorem sum_lintegral_le {ι : Type*} (s : Finset ι) (g : ι → (Fin n → ℝ) → ℝ≥0∞)
    (μ : Measure (Fin n → ℝ)) : ∑ i ∈ s, ∫⁻ X, g i X ∂μ ≤ ∫⁻ X, ∑ i ∈ s, g i X ∂μ := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (add_le_add le_rfl ih).trans (le_lintegral_add _ _)

/-- A lower bound for the expected gap, from the flats of one stage. -/
theorem gap_of_flats (hf : IsDensity f) {S : Finset (ℝ × ℝ)} {c w τ : ℝ} (hc : 0 < c) (hw : 0 < w)
    (hS : ∀ I ∈ S, I.1 < I.2 ∧ I.2 - I.1 ≤ w) (hsum : 1 / 2 ≤ ∑ I ∈ S, (I.2 - I.1))
    (hP : ∀ I ∈ S, ENNReal.ofReal (c * √(n * (I.2 - I.1))) ≤
      ∫⁻ U, (goodMeetings τ I U : ℝ≥0∞) ∂unif n)
    (hgap : ∀ᵐ X ∂sampleLaw f n,
      mMin f X + ∑ I ∈ S, goodMeetings τ I (fun i => cdf f (X i)) ≤ mMax f X) :
    ENNReal.ofReal (c / (2 * √w) * √n) ≤
      ∫⁻ X, ((mMax f X : ℝ≥0∞) - (mMin f X : ℝ≥0∞)) ∂sampleLaw f n := by
  have hw' : 0 < √w := Real.sqrt_pos.2 hw
  have h1 : c / (2 * √w) * √n ≤ ∑ I ∈ S, c * √(n * (I.2 - I.1)) := by
    have h2 : ∀ I ∈ S, c * √n / √w * (I.2 - I.1) ≤ c * √(n * (I.2 - I.1)) := fun I hI => by
      have hl : 0 < I.2 - I.1 := sub_pos.2 (hS I hI).1
      have h3 : (I.2 - I.1) ≤ √(I.2 - I.1) * √w := by
        calc I.2 - I.1 = √(I.2 - I.1) * √(I.2 - I.1) := (Real.mul_self_sqrt hl.le).symm
          _ ≤ _ := by gcongr; exact (hS I hI).2
      rw [Real.sqrt_mul (Nat.cast_nonneg n), div_mul_eq_mul_div, div_le_iff₀ hw']
      calc c * √n * (I.2 - I.1) ≤ c * √n * (√(I.2 - I.1) * √w) := by gcongr
        _ = _ := by ring
    refine le_trans ?_ (Finset.sum_le_sum h2)
    rw [← Finset.mul_sum]
    calc c / (2 * √w) * √n = c * √n / √w * (1 / 2) := by field_simp
      _ ≤ _ := by gcongr
  calc ENNReal.ofReal (c / (2 * √w) * √n)
      ≤ ENNReal.ofReal (∑ I ∈ S, c * √(n * (I.2 - I.1))) := ENNReal.ofReal_le_ofReal h1
    _ = ∑ I ∈ S, ENNReal.ofReal (c * √(n * (I.2 - I.1))) :=
        ENNReal.ofReal_sum_of_nonneg fun I _ => by positivity
    _ ≤ ∑ I ∈ S, ∫⁻ U, (goodMeetings τ I U : ℝ≥0∞) ∂unif n := Finset.sum_le_sum hP
    _ ≤ ∫⁻ U, ∑ I ∈ S, (goodMeetings τ I U : ℝ≥0∞) ∂unif n := sum_lintegral_le _ _ _
    _ ≤ ∫⁻ X, ∑ I ∈ S, (goodMeetings τ I (fun i => cdf f (X i)) : ℝ≥0∞) ∂sampleLaw f n :=
        le_lintegral_sample hf _
    _ ≤ _ := by
        refine lintegral_mono_ae ?_
        filter_upwards [hgap] with X hX
        refine ENNReal.le_sub_of_add_le_left (ENNReal.natCast_ne_top _) ?_
        exact_mod_cast hX

end FreeCuts
