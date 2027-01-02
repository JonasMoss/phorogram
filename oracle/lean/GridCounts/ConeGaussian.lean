module

public import GridCounts.ConeWalk
public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Gaussian walk estimates

For the Gaussian lattice in oracle/notes/ratio-one-general.md, §3, Lemma 1,
the concentration input has no lattice correction. A shift by one standard
deviation bounds the conditional mean overshoot by two.
-/

open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

private theorem shift_le (x : ℝ) :
    gaussianPDFReal 0 1 x * (-x) ≤ gaussianPDFReal 0 1 (x+1) := by
  have h : -x ≤ exp (-x-1/2) := by linarith [add_one_le_exp (-x-1/2)]
  refine le_trans (mul_le_mul_of_nonneg_left h (gaussianPDFReal_nonneg _ _ _)) ?_
  rw [gaussianPDFReal, gaussianPDFReal, mul_assoc, ← exp_add]
  push_cast
  exact le_of_eq (by congr 2; ring)

private theorem shift_tail_bound (a : ℝ) (ha : 0 ≤ a) :
    (∫ x in {x : ℝ | a+x < 0}, -(a+x) ∂gaussianReal 0 1) ≤
    (gaussianReal 0 1).real {x : ℝ | a+x < 0} * 2 := by
  let S := {x : ℝ | a+x < 0}
  have hS : MeasurableSet S := measurableSet_lt (measurable_const.add measurable_id) measurable_const
  let F := S.indicator (gaussianPDFReal 0 1)
  have hF : Integrable F volume := (integrable_gaussianPDFReal _ _).indicator hS
  have he : (∫ x, F x) = (gaussianReal 0 1).real S := by
    unfold F
    rw [integral_indicator hS, measureReal_def,
      gaussianReal_apply_eq_integral 0 one_ne_zero, ENNReal.toReal_ofReal]
    exact integral_nonneg (gaussianPDFReal_nonneg _ _)
  let G := fun x : ℝ => gaussianPDFReal 0 1 x * S.indicator (fun y => -(a+y)) x
  have hbound : ∀ x, 0 ≤ G x ∧ G x ≤ F x + F (x+1) := by
    intro x
    have hn := gaussianPDFReal_nonneg 0 1 x
    unfold G F
    by_cases hx : x ∈ S
    · rw [indicator_of_mem hx, indicator_of_mem hx]
      change a+x < 0 at hx
      refine ⟨mul_nonneg hn (by linarith), ?_⟩
      by_cases hx' : x+1 ∈ S
      · rw [indicator_of_mem hx']
        exact (mul_le_mul_of_nonneg_left (by linarith : -(a+x) ≤ -x) hn).trans
          ((shift_le x).trans (le_add_of_nonneg_left hn))
      · rw [indicator_of_notMem hx', add_zero]
        change ¬ a + (x+1) < 0 at hx'
        exact mul_le_of_le_one_right hn (by linarith)
    · rw [indicator_of_notMem hx, indicator_of_notMem hx, mul_zero, zero_add]
      exact ⟨le_rfl, indicator_nonneg (fun _ _ => gaussianPDFReal_nonneg _ _ _) _⟩
  rw [← integral_indicator hS, integral_gaussianReal_eq_integral_smul one_ne_zero]
  change (∫ x, G x) ≤ _
  refine (integral_mono_of_nonneg
    (Filter.Eventually.of_forall fun x => (hbound x).1)
    (hF.add (hF.comp_add_right 1)) (Filter.Eventually.of_forall fun x => (hbound x).2)).trans ?_
  rw [integral_add' hF (hF.comp_add_right 1), integral_add_right_eq_self, he]
  exact le_of_eq (by rw [mul_two])

private theorem gauss_int (v : ℝ≥0) : Integrable id (gaussianReal 0 v) :=
  (memLp_id_gaussianReal 1).integrable (by simp)

private theorem standard_overshoot (a : ℝ) (ha : 0 ≤ a) :
    0 ≤ ∫ x in {x : ℝ | a+x < 0}, a+x+2 ∂gaussianReal 0 1 := by
  have hi : Integrable (fun x : ℝ => a+x) (gaussianReal 0 1) :=
    (integrable_const _).add (gauss_int 1)
  have hb := shift_tail_bound a ha
  rw [integral_neg] at hb
  rw [integral_add hi.integrableOn (integrable_const _), setIntegral_const, smul_eq_mul]
  linarith


variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {D : Ω → ℝ} {v : ℝ≥0}

/-- The unit normal one-step bound, including the sign obtained on reversal. -/
theorem gaussian_overshoot_of_law (hd : HasLaw D (gaussianReal 0 1) μ)
    (a : ℝ) (ha : 0 ≤ a) :
    0 ≤ ∫ ω in {ω | a+D ω < 0}, a+D ω + 2 ∂μ := by
  have h := standard_overshoot a ha
  have hS : MeasurableSet {x : ℝ | a+x < 0} :=
    measurableSet_lt (measurable_const.add measurable_id) measurable_const
  have hg : Measurable (fun x : ℝ => a+x+2) := by fun_prop
  rw [← hd.map_eq, setIntegral_map hS hg.aestronglyMeasurable hd.aemeasurable] at h
  exact h

private theorem gaussian_square (hd : HasLaw D (gaussianReal 0 v) μ) :
    Integrable (fun ω => (D ω)^2) μ ∧ (∫ ω, (D ω)^2 ∂μ) = (v:ℝ) := by
  have hi : Integrable (fun x : ℝ => x^2) (gaussianReal 0 v) :=
    (memLp_id_gaussianReal' 2 (by simp)).integrable_sq
  have hm : Measurable (fun x : ℝ => x^2) := by fun_prop
  have he := variance_fun_id_gaussianReal (μ := 0) (v := v)
  rw [variance_eq_integral (X := fun x : ℝ => x) measurable_id.aemeasurable, integral_id_gaussianReal] at he
  simp only [sub_zero] at he
  rw [← hd.map_eq, integrable_map_measure hm.aestronglyMeasurable hd.aemeasurable] at hi
  rw [← hd.map_eq, integral_map hd.aemeasurable hm.aestronglyMeasurable] at he
  exact ⟨hi, he⟩

private theorem gaussian_small (hd : HasLaw D (gaussianReal 0 v) μ)
    (hv : 0 < v) (u h : ℝ) (hh : 0 ≤ h) :
    μ.real {ω | |D ω - u| ≤ h} ≤ 2*h / √(v:ℝ) := by
  have ht : MeasurableSet {x : ℝ | |x-u| ≤ h} :=
    measurableSet_le (by fun_prop) measurable_const
  rw [hd.measureReal_eq ht]
  have he : {x : ℝ | |x-u| ≤ h} = Icc (u-h) (u+h) := by
    ext x
    rw [mem_ofPred_eq, abs_le, mem_Icc]
    constructor <;> intro hx <;> constructor <;> linarith [hx.1, hx.2]
  have hv' : 0 < (v:ℝ) := hv
  have hconst : ∀ x, gaussianPDFReal 0 v x ≤ (√(v:ℝ))⁻¹ := by
    intro x
    rw [gaussianPDFReal]
    refine (mul_le_of_le_one_right (by positivity) (exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))).trans ?_
    rw [← one_div, ← one_div]
    apply one_div_le_one_div_of_le (by positivity)
    exact sqrt_le_sqrt (by nlinarith [two_le_pi])
  rw [he, measureReal_def, gaussianReal_apply_eq_integral 0 hv.ne', ENNReal.toReal_ofReal
    (integral_nonneg (gaussianPDFReal_nonneg _ _))]
  refine (setIntegral_mono_on (integrable_gaussianPDFReal 0 v).integrableOn
    (integrableOn_const (measure_Icc_lt_top.ne)) measurableSet_Icc (fun x _ => hconst x)).trans ?_
  rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc, max_eq_left (by linarith)]
  exact le_of_eq (by ring)


/-- Independent Gaussian increments, in units where the variance of each
step is one. The common constant is 2 and the lattice correction is zero. -/
theorem gaussian_walk_inputs {X : ℕ → Ω → ℝ} {N : ℕ}
    (hm : ∀ j, Measurable (step X j)) (hi : iIndepFun (step X) μ)
    (hw : ∀ a b, a < b → b ≤ N →
      HasLaw (X b - X a) (gaussianReal 0 ((b-a : ℕ) : ℝ≥0)) μ) :
    WalkInputs μ X N 2 0 := by
  have single (j : ℕ) (hj : j < N) : HasLaw (step X j) (gaussianReal 0 1) μ := by
    simpa only [Nat.add_sub_cancel_left, Nat.cast_one] using! hw j (j+1) (by omega) hj
  refine ⟨by norm_num, ⟨le_rfl, zero_le_one⟩, hm, hi, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj
    have hd := single j hj
    have ht := gauss_int 1
    rw [← hd.map_eq, integrable_map_measure measurable_id.aestronglyMeasurable
      hd.aemeasurable] at ht
    exact ht
  · intro j hj
    rw [(single j hj).integral_eq, integral_id_gaussianReal]
  · intro j hj Y hY a ha
    refine gaussian_overshoot_of_law ?_ a ha
    rcases hY with rfl|rfl
    · exact single j hj
    · simpa only [neg_zero] using gaussianReal_neg (single j hj)
  · intro a b hab hb
    rcases eq_or_lt_of_le hab with rfl|hlt
    · simp
    obtain ⟨hint, he⟩ := gaussian_square (hw a b hlt hb)
    simp only [Pi.sub_apply, NNReal.coe_natCast] at he hint
    refine ⟨hint, he.le.trans ?_⟩
    nlinarith [show 0 ≤ ((b-a : ℕ) : ℝ) by positivity]
  · intro a b hab hb u h hh
    have hd : 0 < b-a := by omega
    simpa only [Pi.sub_apply, NNReal.coe_natCast, add_zero] using
      gaussian_small (hw a b hab hb) (by positivity) u h hh

end OracleCount.GridCone
