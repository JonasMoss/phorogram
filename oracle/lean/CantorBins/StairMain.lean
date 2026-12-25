module

public import CantorBins.StairLaw
import Mathlib.Tactic

/-!
# Strictly increasing densities close to a staircase: the normal limit

`staircase`: the density `g` is bounded, it is in the class on [0,1], and all its flat intervals
have small probability. For all large `n`, both counts of every strictly increasing density close
enough to `g` have nearly the normal law with the variance `mixedVar (slopeMass g)`. Without flat
intervals this is the variance `limitVar`. `normalAlong_of_stage` collects such steps.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
@[expose] public section
namespace CantorBins.Stair
open TameBins

variable {f g : ℝ → ℝ} {ε : ℝ}

/-- A bounded density on [0,1] has no critical ends. -/
theorem noCritical (hg : Shape g) (hD : IsDomain g (Icc 0 1)) {B : ℝ} (hB : ∀ x, g x ≤ B) :
    NoCritical g := by
  refine noCritical_of_bounded hg hB one_pos ?_
  refine hg.density.integrable.mono' (by have := hg.density.meas; fun_prop)
    (ae_of_all _ fun x => ?_)
  have h0 := hg.density.nonneg x
  rw [Real.rpow_one, Real.norm_of_nonneg (by positivity)]
  by_cases hx : x ∈ Icc (0 : ℝ) 1
  · rw [abs_of_nonneg hx.1]; exact mul_le_of_le_one_left h0 hx.2
  · rw [hD.support x hx, mul_zero]

/-- Both counts of `f` have nearly the normal law with variance `w` for samples of size `n`. -/
def Close (ε : ℝ) (w : ℝ≥0) (f : ℝ → ℝ) (n : ℕ) : Prop :=
  Stage ε ((samples f n).map (centred (least f (Icc 0 1)) f n)) (gaussianReal 0 w) ∧
    Stage ε ((samples f n).map (centred (greatest f (Icc 0 1)) f n)) (gaussianReal 0 w)

/-- **Strictly increasing densities near a staircase with many small steps.** -/
theorem staircase (hε : 0 < ε) : ∃ ρ : ℝ, 0 < ρ ∧ ∀ (g : ℝ → ℝ) (K : ℕ) (J : Fin K → Set ℝ),
    Shape g → IsDomain g (Icc 0 1) → (∃ B, ∀ x, g x ≤ B) → Flats g J →
      (∀ k, (law g).real (J k) ≤ ρ) → ∀ᶠ n : ℕ in atTop, ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
        ∀ f, NearTo g δ f → Close ε (mixedVar (slopeMass g)) f n := by
  obtain ⟨ρ, h0, h1⟩ := clt (ε := ε / 3) (by positivity)
  refine ⟨ρ, h0, fun g K J hg hD ⟨B, hB⟩ hJ hρ => ?_⟩
  have hd := hg.density
  have hc := noCritical hg hD hB
  have h2 := near_law hg hD hc hJ (ε := ε / 3) (by positivity)
  set p : Fin K → ℝ := fun k => (law g).real (J k)
  have hs : slopeMass g + ∑ k, p k = 1 := masses hg hJ
  have hq0 : 0 ≤ slopeMass g := measureReal_nonneg
  have h3 := h1 K (limitVar * (slopeMass g).toNNReal) p (fun k => measureReal_nonneg) hρ
    (by linarith)
  have e : limitVar * (slopeMass g).toNNReal + ((∑ k, p k) * rayVar).toNNReal =
      mixedVar (slopeMass g) := by
    rw [mixedVar, rayVar, show ∑ k, p k = 1 - slopeMass g by linarith]
  rw [e] at h3
  have := mix_prob (limitVar * (slopeMass g).toNNReal) p
  have h4 := stage_of_converges (ε := ε / 3) hd.prob_samples (hasNormalLimit hg hD hc K J hJ).2
    (fun n => (Gap.centred_sq hd hD n).2) (mix_sq _ fun k => measureReal_nonneg).1 (by positivity)
  filter_upwards [h2, h4] with n ⟨δ, d0, d1, h5⟩ h6
  have h7 : Stage (ε / 3 + ε / 3) _ _ := h6.trans h3 (by positivity) (by positivity)
  refine ⟨δ, d0, d1, fun f hf => ?_⟩
  obtain ⟨a1, a2⟩ := h5 f hf
  have key {μ : Measure ℝ}
      (h : Stage (ε / 3) μ ((samples g n).map (centred (greatest g (Icc 0 1)) g n))) :
      Stage ε μ (gaussianReal 0 (mixedVar (slopeMass g))) :=
    (h.trans h7 (by positivity) (by positivity)).weaken (by positivity) (by linarith)
  exact ⟨key a1, key a2⟩

/-- **Without flat intervals** the variance is `limitVar`. -/
theorem no_steps (hg : Shape g) (hD : IsDomain g (Icc 0 1)) (hB : ∃ B, ∀ x, g x ≤ B)
    (h0 : ∀ S, ¬ IsFlat g S) (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop, ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      ∀ f, NearTo g δ f → Close ε limitVar f n := by
  obtain ⟨ρ, -, h1⟩ := staircase hε
  have h2 := h1 g 0 (fun k => k.elim0) hg hD hB ⟨fun k => k.elim0, fun S hS => absurd hS (h0 S)⟩
    fun k => k.elim0
  have e : mixedVar (slopeMass g) = limitVar := by
    rw [slopeMass_eq_one hg h0]; simp [mixedVar]
  rwa [e] at h2

/-- **The normal limit along a sequence, from steps** whose variances converge. -/
theorem normalAlong_of_stage (hf : Density f) (hD : IsDomain f (Icc 0 1)) {N : ℕ → ℕ} {e : ℕ → ℝ}
    (he0 : ∀ j, 0 < e j) (he : Tendsto e atTop (𝓝 0)) {w : ℕ → ℝ≥0} {w₀ : ℝ≥0}
    (hw : Tendsto w atTop (𝓝 w₀)) (h : ∀ j, Close (e j) (w j) f (N j)) : NormalAlong N w₀ f := by
  have key (ε : ℝ) (hε : 0 < ε) : ∀ᶠ j in atTop, Close ε w₀ f (N j) := by
    have h1 : 0 < min 1 (ε / 2) := by positivity
    have hw' : Tendsto (fun j => (w j : ℝ)) atTop (𝓝 w₀) :=
      (NNReal.continuous_coe.tendsto _).comp hw
    filter_upwards [he.eventually_lt_const (half_pos hε),
      Metric.tendsto_nhds.1 hw' _ (pow_pos h1 3)] with j h2 h3
    have h4 := stage_gauss h1 (min_le_left _ _) (v := w j) (w := w₀)
      (by rw [← Real.dist_eq]; exact h3.le)
    have h5 : e j + min 1 (ε / 2) ≤ ε := by linarith [min_le_right 1 (ε / 2)]
    have h6 : 0 < e j + min 1 (ε / 2) := add_pos (he0 j) h1
    exact ⟨((h j).1.trans h4 (he0 j) h1).weaken h6 h5, ((h j).2.trans h4 (he0 j) h1).weaken h6 h5⟩
  have hm (n) := Gap.centred_mem hf hD n
  have hi (n) := Gap.centred_sq hf hD n
  exact ⟨converges_of_stage hf.prob_samples (fun n => (hm n).1) (fun n => (hi n).1) (gauss_sq _).1
      fun ε hε => (key ε hε).mono fun j h => h.1,
    converges_of_stage hf.prob_samples (fun n => (hm n).2.1) (fun n => (hi n).2) (gauss_sq _).1
      fun ε hε => (key ε hε).mono fun j h => h.2⟩

/-- `mixedVar` is continuous, so the variances converge if the slope masses do. -/
theorem continuous_mixedVar : Continuous mixedVar := by unfold mixedVar; fun_prop

end CantorBins.Stair
