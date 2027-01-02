module

public import TwoNormal.Main
import Mathlib.Tactic

/-!
# The variance of the number of bins has no limit

`noVarianceLimit`: there is a smooth density on [0,1], as close to 1 as we like and constant on no
interval, for which neither `Var m⁻ / n` nor `Var m⁺ / n` converges.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal ContDiff
noncomputable section
@[expose] public section
namespace TwoNormal
open TameBins CantorBins

/-- The variance of a count, divided by the number of observations. -/
def varRatio (count : ∀ {n : ℕ}, (Fin n → ℝ) → ℕ) (f : ℝ → ℝ) (n : ℕ) : ℝ :=
  (∫ X, ((count X : ℝ) - ∫ Y, (count Y : ℝ) ∂samples f n) ^ 2 ∂samples f n) / n

theorem varRatio_tendsto {count : ∀ {n : ℕ}, (Fin n → ℝ) → ℕ} {f : ℝ → ℝ} {N : ℕ → ℕ} {w : ℝ≥0}
    (h : ConvergesAlong N f (centred count f) (gaussianReal 0 w)) :
    Tendsto (fun j => varRatio count f (N j)) atTop (𝓝 w) := by
  have h1 := h.2 (fun z => z ^ 2) (by fun_prop) ⟨1, fun z => by
    rw [abs_of_nonneg (sq_nonneg z), Real.norm_eq_abs, sq_abs]; linarith⟩
  have key : ∫ z, z ^ 2 ∂gaussianReal 0 w = w := by
    have h1 := variance_id_gaussianReal (μ := 0) (v := w)
    rw [variance_eq_integral (by fun_prop)] at h1
    simpa using h1
  rw [key] at h1
  refine h1.congr fun j => ?_
  simp only [centred, varRatio, div_pow, Real.sq_sqrt (Nat.cast_nonneg (N j))]
  rw [integral_div]

/-- The two variances of the theorem differ. -/
theorem mixed_ne {s q : ℝ} (hs : 2 - Real.pi / 2 < s) (hq : q < 1) :
    mixedVar q < mixedWith s q := by
  unfold mixedVar mixedWith
  have h0 : 0 ≤ 2 - Real.pi / 2 := by linarith [Real.pi_lt_four]
  gcongr
  rw [Real.toNNReal_lt_toNNReal_iff (mul_pos (by linarith) (by linarith))]
  exact mul_lt_mul_of_pos_left hs (by linarith)

/-- **The variance has no limit.** -/
theorem noVarianceLimit {η : ℝ} (h0 : 0 < η) (h1 : η < 1 / 2) :
    ∃ f, NearOne η f ∧ ContDiffOn ℝ ∞ f (Icc 0 1) ∧
      (∀ a b c : ℝ, 0 ≤ a → a < b → b ≤ 1 → ¬ ∀ x ∈ Ioo a b, f x = c) ∧
      (∀ L : ℝ, ¬ Tendsto (varRatio (least f (Icc 0 1)) f) atTop (𝓝 L)) ∧
      ∀ L : ℝ, ¬ Tendsto (varRatio (greatest f (Icc 0 1)) f) atTop (𝓝 L) := by
  obtain ⟨s, hs, h⟩ := twoVariances
  obtain ⟨f, hf, hc, hq, hn, N, N', hN, hN', hl, hl', -⟩ := h η h0 h1
  have hne : ((mixedVar (slopeMass f) : ℝ≥0) : ℝ) ≠ mixedWith s (slopeMass f) := by
    exact_mod_cast (mixed_ne hs (by linarith)).ne
  refine ⟨f, hf, hc, hn, fun L hL => hne ?_, fun L hL => hne ?_⟩
  · exact (tendsto_nhds_unique (varRatio_tendsto hl.1) (hL.comp hN.tendsto_atTop)).trans
      (tendsto_nhds_unique (varRatio_tendsto hl'.1) (hL.comp hN'.tendsto_atTop)).symm
  · exact (tendsto_nhds_unique (varRatio_tendsto hl.2) (hL.comp hN.tendsto_atTop)).trans
      (tendsto_nhds_unique (varRatio_tendsto hl'.2) (hL.comp hN'.tendsto_atTop)).symm

end TwoNormal
