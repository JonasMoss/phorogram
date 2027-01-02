import Survey.TautString
import Survey.Curves
import StringBins.Count

/-! # The number of bins of the taut string

A remark after Theorem 5.5 of oracle/survey.md. The constant `G` is in TautString.lean, and `natural f` in Curves.lean:
there are n^(1/3) ∫ `natural f` natural lengths in [0,1]. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace Survey
variable {f : ℝ → ℝ}

/-- **The string has at least 1.32 bins per natural length.** Let f be a density in H¹[0,1] with finitely many monotone
pieces. Let the radius r(X) lie between two sequences as in `Radius`. Let B(X) be the bins of the string of this radius.
For every c < 2G their number is at least c times the number of natural lengths, with probability tending to one. And
2G > 1.32. -/
theorem string_bins (hf : Density f) (hm : PiecewiseMonotone f) {lo hi : ℕ → ℝ} (hl : Radius lo) (hh : Radius hi)
    {r : ∀ n, Sample n → ℝ} (hr : ∀ n, Measurable (r n))
    (hin : ∀ᶠ n in atTop, ∀ᵐ X ∂samples f n, r n X ∈ Icc (lo n) (hi n))
    {B : ∀ n, Sample n → Bins} {v : ∀ n, Sample n → ℝ × ℝ → ℝ}
    (hs : ∀ᶠ n in atTop, ∀ᵐ X ∂samples f n, IsString X (r n X) (B n X) (v n X)) :
    1.32 < 2 * G ∧ ∀ c < 2 * G, Likely f fun n X =>
      c * ((n:ℝ)^(1/3:ℝ) * ∫ x in (0:ℝ)..1, natural f x) ≤ (B n X).card := by
  have hG : 1.32 < 2 * G := by
    have := OracleCount.TautRange.tautG_digits.1
    unfold G; norm_num at this ⊢; linarith
  refine ⟨hG, fun c hc => ?_⟩
  have e : ∫ x in (0:ℝ)..1, natural f x = ∫ x in (0:ℝ)..1, OracleCount.EdgePlaces.theta f x := by
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp only [natural, OracleCount.EdgePlaces.theta, sq_abs]
  have h0 : 0 ≤ ∫ x in (0:ℝ)..1, natural f x := by
    refine intervalIntegral.integral_nonneg zero_le_one fun x hx => Real.rpow_nonneg ?_ _
    exact div_nonneg (sq_nonneg _) (hf.nonneg x hx)
  rcases h0.eq_or_lt with h1 | h1
  · simp [Likely, ← h1]
  simp only [samples_eq, isString_iff] at hin hs
  have h := OracleCount.StringBins.count_small hf.h1 hm (radius_iff.mp hl) (radius_iff.mp hh) hr hin hs
    (c := c * ∫ x in (0:ℝ)..1, natural f x) (by rw [← e]; exact mul_lt_mul_of_pos_right hc h1)
  simp only [Likely, samples_eq]
  refine ENNReal.tendsto_nhds_zero.mpr fun ε hε => ?_
  obtain ⟨δ, hδ, h2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hε
  filter_upwards [h δ (by exact_mod_cast hδ)] with n h3
  have := OracleCount.GeneralPilot.sampleLaw_prob hf.h1 n
  refine le_trans ?_ h2.le
  rw [← ENNReal.ofReal_coe_nnreal]
  refine (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) δ.2).mpr (le_of_eq_of_le ?_ h3)
  rw [measureReal_def]
  congr 2
  ext X
  simp only [mem_ofPred_eq, mem_compl_iff]
  rw [show c * ((n:ℝ)^(1/3:ℝ) * ∫ x in (0:ℝ)..1, natural f x) =
    c * (∫ x in (0:ℝ)..1, natural f x) * (n:ℝ)^(1/3:ℝ) by ring]

end Survey
