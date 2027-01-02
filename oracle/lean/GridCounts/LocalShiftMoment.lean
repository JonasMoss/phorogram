module
public import GridCounts.LocalShiftGaussian
public import GridCounts.LocalSplice
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

/-! # The Gaussian score under the outside law

For oracle/notes/ratio-one-general.md, §4, Lemma 4. The square of
the score is bounded by the rescaled Gaussian kernel itself. Thus
its mean is O(b) for any outside law with bounded density.
-/

open MeasureTheory ProbabilityTheory Set Real
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {P : Measure ℝ} {A : Set ℝ} {χ : ℝ → ℝ} {b D : ℝ}

theorem localGaussianScore_sq_le (hb : 0 < b) (hχ : ∀ t, |χ t| ≤ 1) (x t : ℝ) :
    localGaussianScore χ b x t ^ 2 ≤ b * gaussKernel b (x-t) := by
  let u := (x-t)/b
  have he : u^2 * gaussKernel 1 u ≤ 1 := by
    rw [gaussKernel,div_one,one_mul,neg_div,Real.exp_neg,← mul_div_assoc,← div_eq_mul_inv,
      div_le_iff₀ (by positivity),one_mul,div_le_iff₀ (by positivity)]
    have hπ : 2 ≤ √(2 * Real.pi) := Real.le_sqrt_of_sq_le (by linarith [Real.pi_gt_three])
    exact le_trans (by linarith [Real.add_one_le_exp (u^2/2)] :
      u^2 ≤ 2 * Real.exp (u^2/2)) (mul_le_mul_of_nonneg_right hπ (Real.exp_pos _).le)
  have hK : gaussKernel 1 u = b * gaussKernel b (x-t) := by
    simp only [gaussKernel,u,div_one,one_mul]
    field_simp
  rw [localGaussianScore_eq,← hK,mul_pow,mul_pow,neg_sq,sq (gaussKernel 1 u),
    ← mul_assoc (u^2)]
  have hg := gaussKernel_nonneg zero_le_one u
  have hχ2 : χ t ^ 2 ≤ 1 := by simpa using pow_le_one₀ (abs_nonneg _) (hχ t) (n := 2)
  exact (mul_le_of_le_one_left (by positivity) hχ2).trans
    (mul_le_of_le_one_left (gaussKernel_nonneg zero_le_one _) he)

theorem localGaussianScore_moment (hd : 0 ≤ D) (hp : P ≤ ENNReal.ofReal D • volume)
    (hb : 0 < b) (hmχ : Measurable χ) (hχ : ∀ t, |χ t| ≤ 1) (x : ℝ) :
    MemLp (localGaussianScore χ b x) 2 P ∧
      (∫ t, localGaussianScore χ b x t ^ 2 ∂P) ≤ D*b := by
  have he : (∫ t, gaussKernel b (x-t)) = 1 := by
    simpa using smooth_eq hb (fun _ => 1) x
  have hi : Integrable (fun t => gaussKernel b (x-t)) := by
    by_contra h
    exact one_ne_zero (he.symm.trans (integral_undef h))
  have hD := ((hi.const_mul b).smul_measure (ENNReal.ofReal_ne_top (r := D)))
  have hh := localGaussianScore_sq_le hb hχ x
  have hm := measurable_localGaussianScore hmχ b x
  have h2 : Integrable (fun t => localGaussianScore χ b x t ^ 2) P :=
    (hD.mono_measure hp).mono' (by fun_prop) (ae_of_all _ fun t => by
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      exact hh t)
  refine ⟨(memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr h2,
    (integral_mono h2 (hD.mono_measure hp) hh).trans ?_⟩
  refine (integral_mono_measure hp (ae_of_all _ fun t =>
    mul_nonneg hb.le (gaussKernel_nonneg hb.le _)) hD).trans_eq ?_
  rw [integral_smul_measure,ENNReal.toReal_ofReal hd,integral_const_mul,he,mul_one,smul_eq_mul]

variable [IsProbabilityMeasure P]

theorem outside_le_volume (hp : P ≤ ENNReal.ofReal D • volume)
    (ha : MeasurableSet A) (h : P.real A ≤ 1/2) :
    outsideLaw P A ≤ ENNReal.ofReal (2*D) • volume := by
  have hpos : 1/2 ≤ P.real Aᶜ := by
    rw [measureReal_compl ha,probReal_univ]
    linarith
  have hi : (P Aᶜ)⁻¹ ≤ ENNReal.ofReal 2 := by
    rw [← ENNReal.ofReal_toReal (ENNReal.inv_ne_top.mpr (outside_ne_zero P ha (by linarith))),
      ENNReal.toReal_inv]
    exact ENNReal.ofReal_le_ofReal ((inv_le_iff_one_le_mul₀
      (show 0 < P.real Aᶜ by linarith)).mpr (by linarith))
  refine Measure.le_iff.mpr fun s _ => ?_
  rw [outsideLaw,smul_apply,smul_eq_mul,smul_apply,smul_eq_mul,
    ENNReal.ofReal_mul zero_le_two,mul_assoc]
  exact mul_le_mul' hi ((Measure.restrict_le_self s).trans (hp s))

theorem localGaussianScore_outside_moment (hd : 0 ≤ D) (hp : P ≤ ENNReal.ofReal D • volume)
    (ha : MeasurableSet A) (h : P.real A ≤ 1/2) (hb : 0 < b)
    (hmχ : Measurable χ) (hχ : ∀ t, |χ t| ≤ 1) (x : ℝ) :
    MemLp (localGaussianScore χ b x) 2 (outsideLaw P A) ∧
      (∫ t, localGaussianScore χ b x t ^ 2 ∂outsideLaw P A) ≤ 2*D*b :=
  localGaussianScore_moment (mul_nonneg zero_le_two hd)
    (outside_le_volume hp ha h) hb hmχ hχ x

end OracleCount.GridCone
