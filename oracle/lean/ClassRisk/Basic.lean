import LocalMinimax.Average

/-! # A class of densities with poles

`InClass α p L f`: f is a density on [0,1] in L², and its L^p modulus at step h is at most L h^α. This is the class of
Theorem 8 of `oracle/entries/roughness.md`. The integral of |f(x+h) - f(x)|^p is a Lebesgue integral of a nonnegative
function, so nothing has to be assumed about its being finite.

`two_points`: two densities whose sample laws both lie above one measure of mass c cannot both be estimated well. -/

open Set MeasureTheory Function Filter
open scoped ENNReal Topology
noncomputable section
namespace OracleCount.ClassRisk
open GeneralPilot LocalMinimax

/-- The densities f on [0,1] in L² with ∫_0^(1-h) |f(x+h) - f(x)|^p dx ≤ (L h^α)^p for 0 < h < 1. -/
structure InClass (α p L : ℝ) (f : ℝ → ℝ) : Prop where
  meas : Measurable f
  nonneg : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ f x
  mass : ∫ x in (0:ℝ)..1, f x = 1
  square : MemLp f 2 (volume.restrict (Icc 0 1))
  steps : ∀ h ∈ Ioo (0:ℝ) 1, ∫⁻ x in Icc 0 (1-h), ENNReal.ofReal (|f (x+h) - f x|^p) ≤ ENNReal.ofReal ((L*h^α)^p)

/-- A bounded measurable density is in the class if its steps are small. -/
theorem InClass.of_bdd {α p L C : ℝ} {f : ℝ → ℝ} (hm : Measurable f) (h0 : ∀ x, 0 ≤ f x) (hC : ∀ x, f x ≤ C)
    (h1 : ∫ x in (0:ℝ)..1, f x = 1)
    (h : ∀ h ∈ Ioo (0:ℝ) 1, ∫⁻ x in Icc 0 (1-h), ENNReal.ofReal (|f (x+h) - f x|^p) ≤ ENNReal.ofReal ((L*h^α)^p)) :
    InClass α p L f :=
  ⟨hm, fun x _ => h0 x, h1, MemLp.of_bound hm.aestronglyMeasurable C (ae_of_all _ fun x => by
    rw [Real.norm_of_nonneg (h0 x)]; exact hC x), h⟩

/-- The squared distance of two functions is at most twice the sum of their distances from a third. -/
theorem dist_split {μ : Measure ℝ} {e f g : ℝ → ℝ} (he : Measurable e) (hf : Measurable f) :
    ∫⁻ x, ENNReal.ofReal ((f x - g x)^2) ∂μ ≤
      2 * ((∫⁻ x, ENNReal.ofReal ((e x - f x)^2) ∂μ) + ∫⁻ x, ENNReal.ofReal ((e x - g x)^2) ∂μ) := by
  have hm : Measurable fun x => ENNReal.ofReal ((e x - f x)^2) := ((he.sub hf).pow_const 2).ennreal_ofReal
  rw [← lintegral_add_left hm, ← lintegral_const_mul' _ _ (by norm_num)]
  refine lintegral_mono fun x => ?_
  rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), show (2:ℝ≥0∞) = ENNReal.ofReal 2 by simp,
    ← ENNReal.ofReal_mul (by norm_num)]
  exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg ((e x - f x) + (e x - g x))])

/-- **Two points.** Let ρ lie below both sample laws. Then the losses on the set S add up to at least half
the squared distance on S times the mass of ρ. -/
theorem two_points {n : ℕ} {est : (Fin n → ℝ) → ℝ → ℝ} (hest : Measurable (uncurry est)) {f g : ℝ → ℝ}
    (hf : Measurable f) {ρ : Measure (Fin n → ℝ)} (h1 : ρ ≤ sampleLaw f n) (h2 : ρ ≤ sampleLaw g n) (S : Set ℝ) :
    ρ univ * (∫⁻ x in S, ENNReal.ofReal ((f x - g x)^2)) ≤
      2 * ((∫⁻ X, (∫⁻ x in S, ENNReal.ofReal ((est X x - f x)^2)) ∂sampleLaw f n) +
        ∫⁻ X, (∫⁻ x in S, ENNReal.ofReal ((est X x - g x)^2)) ∂sampleLaw g n) := by
  have hm : Measurable fun X => ∫⁻ x in S, ENNReal.ofReal ((est X x - f x)^2) :=
    (((hest.sub (hf.comp measurable_snd)).pow_const 2).ennreal_ofReal).lintegral_prod_right'
  calc _ = ∫⁻ _X, (∫⁻ x in S, ENNReal.ofReal ((f x - g x)^2)) ∂ρ := by rw [lintegral_const, mul_comm]
    _ ≤ ∫⁻ X, 2 * ((∫⁻ x in S, ENNReal.ofReal ((est X x - f x)^2)) +
          ∫⁻ x in S, ENNReal.ofReal ((est X x - g x)^2)) ∂ρ :=
        lintegral_mono fun X => dist_split (hest.comp measurable_prodMk_left) hf
    _ = 2 * ((∫⁻ X, (∫⁻ x in S, ENNReal.ofReal ((est X x - f x)^2)) ∂ρ) +
          ∫⁻ X, (∫⁻ x in S, ENNReal.ofReal ((est X x - g x)^2)) ∂ρ) := by
        rw [lintegral_const_mul' _ _ (by norm_num), lintegral_add_left hm]
    _ ≤ _ := by gcongr

end OracleCount.ClassRisk
