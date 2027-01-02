module

public import PseudoRegular.SixMerge
import Mathlib.Tactic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Distributions.Gaussian.Real

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular
open SharpRisk

private theorem gauss_window (x : ℝ) {a : ℝ} (ha : 0 < a) :
    gaussianReal 0 1 (Icc (x-a) (x+a)) ≤ ENNReal.ofReal (2*a) := by
  rw [gaussianReal_apply_eq_integral _ one_ne_zero]
  apply ENNReal.ofReal_le_ofReal
  have h1 (y : ℝ) : gaussianPDFReal 0 1 y ≤ 1 := by
    rw [gaussianPDFReal]
    refine (mul_le_of_le_one_left (Real.exp_pos _).le ?_).trans ?_
    · apply inv_le_one_of_one_le₀
      apply Real.one_le_sqrt.mpr
      norm_num
      linarith [Real.two_le_pi]
    · apply Real.exp_le_one_iff.mpr
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
  refine (setIntegral_mono_on (integrable_gaussianPDFReal 0 1).integrableOn
    (integrableOn_const (by simp)) measurableSet_Icc (fun y _ => h1 y)).trans_eq ?_
  rw [setIntegral_const,Real.volume_real_Icc_of_le (by linarith),smul_eq_mul]
  ring

private def ballSet (a : ℝ) : Set (ℝ × (Fin 5 → ℝ)) :=
  {p | ∀ j, p.2 j ∈ Icc (p.1-a) (p.1+a)}

private theorem ballSet_meas (a : ℝ) : MeasurableSet (ballSet a) := by
  rw [ballSet,ofPred_forall]
  refine MeasurableSet.iInter fun j => ?_
  exact (measurableSet_le (by fun_prop : Measurable fun p : ℝ × (Fin 5 → ℝ) => p.1-a)
    (by fun_prop : Measurable fun p : ℝ × (Fin 5 → ℝ) => p.2 j)).inter
    (measurableSet_le (by fun_prop : Measurable fun p : ℝ × (Fin 5 → ℝ) => p.2 j)
      (by fun_prop : Measurable fun p : ℝ × (Fin 5 → ℝ) => p.1+a))

private theorem ballSet_bound {a : ℝ} (ha : 0 < a) :
    ((gaussianReal 0 1).prod (Measure.pi fun _ : Fin 5 => gaussianReal 0 1)) (ballSet a) ≤
      (ENNReal.ofReal (2*a)) ^ 5 := by
  rw [Measure.prod_apply (ballSet_meas _)]
  refine (lintegral_mono (g := fun _ => (ENNReal.ofReal (2*a)) ^ 5) fun x => ?_).trans_eq
    (by simp)
  have he : Prod.mk x ⁻¹' ballSet a = univ.pi (fun _ : Fin 5 => Icc (x-a) (x+a)) := by
    ext y
    simp only [ballSet,mem_preimage,mem_pi,mem_univ, mem_ofPred_eq,forall_true_left]
  rw [he,Measure.pi_pi]
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  exact pow_le_pow_left₀ (by simp) (gauss_window x ha) _

private theorem group_shift (i w k : ℕ) (g : ℕ → ℝ) :
    groupSum w (fun l => g (i+l)) k =
      (√w)⁻¹ * ∑ l ∈ Finset.Ico (i+k*w) (i+(k+1)*w), g l := by
  rw [groupSum,Finset.sum_Ico_eq_sum_range,Nat.succ_mul,← add_assoc,Nat.add_sub_cancel_left,
    ← Fin.sum_univ_eq_sum_range]
  simp only [add_assoc, Nat.mul_comm k w]

/-- Five independent restrictions remain once the first increment is given. -/
theorem rare_ball (i w : ℕ) (hw : 0 < w) {r : ℝ} (hr : 0 < r) :
    gaussLaw.real {g | ∀ k : ℕ, k < 6 →
      |(∑ l ∈ Finset.Ico (i+k*w) (i+(k+1)*w), g l) -
       (∑ l ∈ Finset.Ico i (i+w), g l)| ≤ r} ≤ (2*r / Real.sqrt w)^5 := by
  let a := r / √w
  have ha : 0 < a := by unfold a; positivity
  have h₁ : MeasurePreserving (fun g : ℕ → ℝ => fun l => g (i+l)) gaussLaw gaussLaw :=
    ⟨by fun_prop, gaussLaw_shift i⟩
  have h₂ : MeasurePreserving (groupSum w) gaussLaw gaussLaw :=
    ⟨groupSum_measurable w,gaussLaw_group hw⟩
  have h₃ : MeasurePreserving (fun g : ℕ → ℝ => fun j : Fin 6 => g j)
      gaussLaw (Measure.pi fun _ : Fin 6 => gaussianReal 0 1) :=
    ⟨by fun_prop,gaussLaw_fin 6⟩
  have h₄ := measurePreserving_piFinSuccAbove (n := 5) (α := fun _ => ℝ)
    (fun _ => gaussianReal 0 1) 0
  have h := h₄.comp (h₃.comp (h₂.comp h₁))
  rw [measureReal_def,mul_div_assoc,← show a = r / √w from rfl]
  apply ENNReal.toReal_le_of_le_ofReal (by positivity)
  rw [ENNReal.ofReal_pow (by positivity)]
  refine le_trans (measure_mono ?_) ((h.measure_preimage
    (ballSet_meas a).nullMeasurableSet).le.trans (ballSet_bound ha))
  intro g hg j
  change groupSum w (fun l => g (i+l)) ((0 : Fin 6).succAbove j).val ∈
    Icc (groupSum w (fun l => g (i+l)) 0 - a) (groupSum w (fun l => g (i+l)) 0 + a)
  set k := (0 : Fin 6).succAbove j
  rw [group_shift,group_shift,zero_mul,zero_add,add_zero,one_mul]
  have hh := mul_le_mul_of_nonneg_left (hg k k.isLt) (show 0 ≤ (√w)⁻¹ by positivity)
  rw [← abs_of_nonneg (show 0 ≤ (√w)⁻¹ by positivity),← abs_mul,
    abs_of_nonneg (show 0 ≤ (√w)⁻¹ by positivity), mul_sub, abs_le] at hh
  unfold a
  rw [div_eq_inv_mul]
  exact ⟨by linarith [hh.2,hh.1],by linarith [hh.2,hh.1]⟩

end OracleCount.PseudoRegular
