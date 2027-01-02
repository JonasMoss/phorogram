module
public import GridCounts.ConeNoTie
public import GridCounts.ConeSlice
import Mathlib.Tactic

/-! # Conditional Gaussian slope intervals

For oracle/notes/ratio-one-general.md §8, hypothesis (J).
After fixing the previous slope, the next Brownian increment must
land in an interval of length twice the slope tolerance times the
new edge width. Its density is at most the reciprocal root width.
-/

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {Y : Ω → ℝ} {u B : ℝ}

omit [IsProbabilityMeasure μ] in
theorem stable_slope_interval (hu : 0 < u) (hb : 0 ≤ B)
    (hy : HasLaw Y (gaussianReal 0 u.toNNReal) μ) (a : ℝ) :
    μ.real {ω | |Y ω/u-a| ≤ B} ≤ 2*B*√u := by
  have he : {ω | |Y ω/u-a| ≤ B} = Y ⁻¹' Icc ((a-B)*u) ((a+B)*u) := by
    ext ω
    rw [mem_ofPred_eq,abs_le,mem_preimage,mem_Icc]
    rw [← le_div_iff₀ hu,← div_le_iff₀ hu]
    constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]
  have hv : 0 < u.toNNReal := Real.toNNReal_pos.mpr hu
  have hd (x : ℝ) : gaussianPDFReal 0 u.toNNReal x ≤ (√u)⁻¹ := by
    rw [gaussianPDFReal,Real.coe_toNNReal _ hu.le]
    refine (mul_le_of_le_one_right (by positivity) (exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))).trans ?_
    rw [← one_div,← one_div]
    apply one_div_le_one_div_of_le (by positivity)
    exact sqrt_le_sqrt (by nlinarith [two_le_pi])
  have hmu : μ.real (Y ⁻¹' Icc ((a-B)*u) ((a+B)*u)) =
      (gaussianReal 0 u.toNNReal).real (Icc ((a-B)*u) ((a+B)*u)) :=
    hy.measureReal_eq measurableSet_Icc
  rw [he,hmu,measureReal_def,
    gaussianReal_apply_eq_integral 0 hv.ne',ENNReal.toReal_ofReal
    (integral_nonneg (gaussianPDFReal_nonneg _ _))]
  refine (setIntegral_mono_on (integrable_gaussianPDFReal 0 u.toNNReal).integrableOn
    (integrableOn_const (measure_Icc_lt_top.ne)) measurableSet_Icc (fun x _ => hd x)).trans ?_
  rw [setIntegral_const,smul_eq_mul,Real.volume_real_Icc,max_eq_left (by nlinarith)]
  apply le_of_eq
  field_simp
  rw [sq_sqrt hu.le]
  ring

theorem stable_slope_conditional {X : Ω → α} {E : Set α} {g : α → ℝ}
    (hx : Measurable X) (he : MeasurableSet E) (hg : Measurable g) (hym : Measurable Y)
    (hy : HasLaw Y (gaussianReal 0 u.toNNReal) μ) (hi : IndepFun X Y μ)
    (hu : 0 < u) (hb : 0 ≤ B) :
    μ.real {ω | X ω ∈ E ∧ |Y ω/u - g (X ω)| ≤ B} ≤ μ.real (X ⁻¹' E) * (2*B*√u) := by
  let S := {z : α × ℝ | z.1 ∈ E ∧ |z.2/u - g z.1| ≤ B}
  let G := E.indicator (fun _ => 2*B*√u)
  have hs : MeasurableSet S := (he.preimage measurable_fst).inter
    (measurableSet_le (show Measurable (fun z : α × ℝ => |z.2/u - g z.1|) by fun_prop)
      measurable_const)
  have hm : Measurable G := measurable_const.indicator he
  have hid : G ∘ X = (X ⁻¹' E).indicator (fun _ => 2*B*√u) := by
    funext ω
    simp [G,Set.indicator]
  have hn : Integrable (G ∘ X) μ := by
    rw [hid]
    exact (integrable_const _).indicator (he.preimage hx)
  refine (slice_bound hx hym hi hs hm hn ?_).trans_eq ?_
  · intro a
    by_cases ha : a ∈ E
    · simpa [S,G,ha] using stable_slope_interval hu hb hy (g a)
    simp [S,G,ha]
  change (∫ ω, (G ∘ X) ω ∂μ) = _
  rw [hid,integral_indicator_const _ (he.preimage hx),smul_eq_mul]

end OracleCount.GridCone
