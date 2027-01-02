module
public import GridCounts.LocalShiftVariance
import Mathlib.Tactic

/-! # Two independent draws of the inside observations

For oracle/notes/ratio-one-general.md, §4, Lemma 4. Compare the inside
contributions from two iid samples, retaining their random counts.
The mean squared shift is twice the single-sample variance.
-/

open MeasureTheory ProbabilityTheory Set Real
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

theorem local_copy_sq {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    [IsProbabilityMeasure Q] {Z : Ω → ℝ} (hz : MemLp Z 2 Q) :
    (∫ w, (Z w.1 - Z w.2)^2 ∂Q.prod Q) = 2 * variance Z Q := by
  have hi := hz.integrable one_le_two
  have h1 : Integrable (fun w : Ω × Ω => Z w.1 ^ 2) (Q.prod Q) :=
    hz.integrable_sq.comp_fst _
  have h2 : Integrable (fun w : Ω × Ω => Z w.2 ^ 2) (Q.prod Q) :=
    hz.integrable_sq.comp_snd _
  have h3 := hi.mul_prod hi
  have he : (fun w : Ω × Ω => (Z w.1 - Z w.2)^2) =
      fun w => Z w.1 ^ 2 + Z w.2 ^ 2 - 2 * (Z w.1 * Z w.2) := by funext w; ring
  have h4 := h1.add h2
  simp only [Pi.add_def] at h4
  rw [he,integral_sub h4 (h3.const_mul 2),integral_add h1 h2,
    integral_const_mul,integral_prod_mul,integral_fun_fst fun x => Z x^2,
    integral_fun_snd fun x => Z x^2,variance_eq_sub hz]
  simp only [probReal_univ,one_smul,Pi.pow_apply]
  ring

theorem inside_slope_copy_sq {P : Measure ℝ} [IsProbabilityMeasure P] {A : Set ℝ}
    {Y : ℝ → ℝ} {n : ℕ} {b R T M D : ℝ} (ht : 0 < T) (hc : T^3 = (n:ℝ)) (hb : 0 < b)
    (hr : 0 ≤ R) (hd : 0 ≤ D) (ha : MeasurableSet A) (hm : P.real A ≤ M*R/T)
    (hy : Measurable Y) (h : ∀ t ∈ A, |Y t| ≤ D*R/(T*b)) :
    (∫ w, (insideSlope A Y b w.1 - insideSlope A Y b w.2)^2
      ∂(iidLaw P n).prod (iidLaw P n)) ≤ 2*M*D^2*R^3 / ((n:ℝ)*b^3)^2 := by
  have h2 := (inside_score_variance P ha hy (by positivity) h).1
  have hs : MemLp (insideSlope A Y b) 2 (iidLaw P n) := by
    unfold insideSlope
    have hu : MemLp (fun X : Fin n → ℝ => ∑ i, A.indicator Y (X i)) 2 (iidLaw P n) :=
      memLp_finsetSum _ fun i _ =>
        h2.comp_measurePreserving (measurePreserving_eval (fun _ : Fin n => P) i)
    simpa only [div_eq_mul_inv] using hu.mul_const ((n:ℝ)*b^2)⁻¹
  rw [local_copy_sq hs]
  exact (mul_le_mul_of_nonneg_left (inside_slope_variance ht hc hb hr hd ha hm hy h)
    zero_le_two).trans_eq (by ring)

end OracleCount.GridCone
