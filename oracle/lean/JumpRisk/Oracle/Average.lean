module

public import JumpRisk.Oracle.Block
public import SharpRisk.Average

/-! # The average over the blocks

`VDens f M v`: a bounded density with a derivative almost everywhere, whose increments are bounded
by those of a monotone function v. The mean optima of the blocks, cut off at a constant, converge
in the mean to the risks of the Gaussian model. A property of the blocks can be added, if it holds
in the end at almost every point of a set. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.JumpRisk
open GeneralPilot hiding bias
open SharpRisk

variable {f v : ℝ → ℝ} {M K : ℝ} {n N T k m J : ℕ}

/-- A bounded density whose increments are bounded by those of a monotone function. -/
structure VDens (f : ℝ → ℝ) (M : ℝ) (v : ℝ → ℝ) : Prop extends BDens f M where
  diff : ∀ᵐ x ∂unitVol, HasDerivAt f (deriv f x) x
  int_deriv : Integrable (deriv f) unitVol
  mono_v : MonotoneOn v (Icc 0 1)
  var : ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, x ≤ y → |f y - f x| ≤ v y - v x

/-- Mean of the best mesh loss in block J, times n. -/
def blockRisk (f : ℝ → ℝ) (n N m J : ℕ) : ℝ := ∫ X, blockOpt f X N m J ∂iidLaw (densLaw f) n

theorem blockRisk_nonneg (f : ℝ → ℝ) (n N m J : ℕ) : 0 ≤ blockRisk f n N m J :=
  integral_nonneg fun X => blockOpt_nonneg f X N m J

/-- The scaled risk of the model at x. -/
def pointRisk (f : ℝ → ℝ) (T k : ℕ) (x : ℝ) : ℝ := modelRisk |deriv f x| (f x) (1/k) (T*k)

/-- The integrand of the limit constant. -/
def rate (f : ℝ → ℝ) (x : ℝ) : ℝ := (f x * |deriv f x|)^(2/3:ℝ)

theorem BDens.pointRisk_measurable (h : BDens f M) (T k : ℕ) : Measurable (pointRisk f T k) :=
  (modelRisk_continuous (1/k) (T*k)).measurable.comp
    ((continuous_abs.measurable.comp (measurable_deriv f)).prodMk h.meas)

theorem BDens.pointRisk_nonneg (h : BDens f M) (T k : ℕ) (x : ℝ) : 0 ≤ pointRisk f T k x :=
  modelRisk_nonneg _ (h.nonneg x) (by positivity) _

theorem BDens.rate_nonneg (h : BDens f M) (x : ℝ) : 0 ≤ rate f x :=
  Real.rpow_nonneg (mul_nonneg (h.nonneg x) (abs_nonneg _)) _

theorem BDens.rate_measurable (h : BDens f M) : Measurable (rate f) :=
  (h.meas.mul (continuous_abs.measurable.comp (measurable_deriv f))).pow_const _

namespace VDens
variable (h : VDens f M v)
include h

theorem rate_integrable : Integrable (rate f) unitVol := by
  refine ((integrable_const (1:ℝ)).add (h.int_deriv.norm.const_mul M)).mono'
    h.rate_measurable.aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (h.rate_nonneg x)]
  have h0 : 0 ≤ f x * |deriv f x| := mul_nonneg (h.nonneg x) (abs_nonneg _)
  have h1 : f x * |deriv f x| ≤ M * ‖deriv f x‖ :=
    mul_le_mul_of_nonneg_right (h.le x) (abs_nonneg _)
  change (f x * |deriv f x|)^(2/3:ℝ) ≤ 1 + M * ‖deriv f x‖
  rcases le_total (f x * |deriv f x|) 1 with h2 | h2
  · linarith [Real.rpow_le_one h0 h2 (by norm_num : (0:ℝ) ≤ 2/3)]
  · have := Real.rpow_le_rpow_of_exponent_le h2 (by norm_num : (2/3:ℝ) ≤ 1)
    rw [Real.rpow_one] at this; linarith

open Classical in
/-- **The average over the blocks.** -/
theorem average (hT : 0 < T) (hk : 0 < k) {S : Set ℝ} (hS : MeasurableSet S)
    {P : ℕ → ℕ → Prop} (hP : ∀ᵐ x ∂unitVol, x ∈ S → ∀ᶠ n in atTop, P n ⌊(blocks T n:ℝ)*x⌋₊)
    (hK : 0 ≤ K) :
    Tendsto (fun n : ℕ => ∫ x, S.indicator (fun x => if P n ⌊(blocks T n:ℝ)*x⌋₊ then
      min (blockRisk f n (blocks T n) (T*k) ⌊(blocks T n:ℝ)*x⌋₊) K else 0) x ∂unitVol) atTop
        (𝓝 (∫ x, S.indicator (fun x => min (pointRisk f T k x) K) x ∂unitVol)) := by
  refine tendsto_integral_of_dominated_convergence (fun _ => K) (fun n => ?_)
    (integrable_const K) (fun n => ae_of_all _ fun x => ?_) ?_
  · exact ((step_measurable (fun J => if P n J then
      min (blockRisk f n (blocks T n) (T*k) J) K else 0) _).indicator hS).aestronglyMeasurable
  · by_cases hx : x ∈ S
    · rw [indicator_of_mem hx]
      split_ifs
      · rw [Real.norm_of_nonneg (le_min (blockRisk_nonneg _ _ _ _ _) hK)]
        exact min_le_right _ _
      · simpa using hK
    · rw [indicator_of_notMem hx]; simpa using hK
  · have h1 : ∀ᵐ x ∂unitVol, x ∈ Ico (0:ℝ) 1 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc,
        ae_restrict_of_ae (Measure.ae_ne volume (1:ℝ))] with x hx h1
      exact ⟨hx.1.le, hx.2.lt_of_ne h1⟩
    filter_upwards [h1, h.diff, hP] with x hx hd hp
    by_cases hxS : x ∈ S
    · simp only [indicator_of_mem hxS]
      refine ((h.block_limit hT hk hx hd).min tendsto_const_nhds).congr' ?_
      filter_upwards [hp hxS] with n hn
      rw [ite_eq_left hn]; rfl
    · simp only [indicator_of_notMem hxS]; exact tendsto_const_nhds

end VDens
end OracleCount.JumpRisk
