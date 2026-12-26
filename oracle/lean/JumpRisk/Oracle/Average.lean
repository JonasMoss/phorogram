module

public import JumpRisk.Oracle.Block
public import SharpRisk.Average

/-! # The average over the blocks

`VDens f M v`: a bounded density with a derivative almost everywhere, whose increments are bounded
by those of a monotone function v. The mean optima of the blocks, cut off at a constant, converge
in the mean to the risks of the Gaussian model. A property of the blocks can be added, if it holds
in the end at almost every point of a set. An example is that the block lies inside [α,β]. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.JumpRisk
open GeneralPilot hiding bias
open SharpRisk

variable {f v : ℝ → ℝ} {M K α β κ : ℝ} {n N T k m J : ℕ}

/-- A bounded density whose increments are bounded by those of a monotone function. -/
structure VDens (f : ℝ → ℝ) (M : ℝ) (v : ℝ → ℝ) : Prop extends BDens f M where
  diff : ∀ᵐ x ∂unitVol, HasDerivAt f (deriv f x) x
  int_deriv : Integrable (deriv f) unitVol
  mono_v : MonotoneOn v (Icc 0 1)
  var : ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, x ≤ y → |f y - f x| ≤ v y - v x

/-- A function has bounded variation if the increments of another such function bound its own. -/
theorem bv_of_var {s : Set ℝ} (hv : BoundedVariationOn v s)
    (h : ∀ x ∈ s, ∀ y ∈ s, x ≤ y → |f y - f x| ≤ v y - v x) : BoundedVariationOn f s :=
  ne_top_of_le_ne_top hv (iSup_mono fun p => Finset.sum_le_sum fun i _ => by
    rw [edist_dist, edist_dist]
    exact ENNReal.ofReal_le_ofReal ((h _ (p.2.2.2 i) _ (p.2.2.2 (i+1))
      (p.2.2.1 (Nat.le_succ i))).trans (le_abs_self _)))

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

theorem ae_Ioo : ∀ᵐ x ∂unitVol, x ∈ Ioo (0:ℝ) 1 := by
  filter_upwards [ae_restrict_mem measurableSet_Ioc,
    ae_restrict_of_ae (Measure.ae_ne volume (1:ℝ))] with x hx h1
  exact ⟨hx.1, hx.2.lt_of_ne h1⟩

/-! ### The blocks inside a part of [0,1] -/

/-- The integral over a part of [0,1]. -/
theorem integral_part {α β : ℝ} (hα : 0 ≤ α) (hαβ : α ≤ β) (hβ : β ≤ 1) (u : ℝ → ℝ) :
    ∫ x, (Icc α β).indicator u x ∂unitVol = ∫ x in α..β, u x := by
  rw [integral_indicator measurableSet_Icc, unitVol, Measure.restrict_restrict measurableSet_Icc,
    intervalIntegral.integral_of_le hαβ]
  refine setIntegral_congr_set ?_
  have : Ioc α β = Ioc α β ∩ Ioc 0 1 := (inter_eq_left.mpr (Ioc_subset_Ioc hα hβ)).symm
  rw [this]
  exact Ioc_ae_eq_Icc.symm.inter EventuallyEqSet.rfl

/-- The blocks inside [α,β]. -/
def innerBlocks (α β : ℝ) (N : ℕ) : Finset ℕ := Finset.Ico ⌈α*N⌉₊ ⌊β*N⌋₊

/-- The block of a point of [α,β] lies inside [α,β] in the end. -/
theorem ae_inner {T : ℕ} (hT : 0 < T) (α β : ℝ) : ∀ᵐ x ∂unitVol, x ∈ Icc α β →
    ∀ᶠ n in atTop, ⌊(blocks T n:ℝ)*x⌋₊ ∈ innerBlocks α β (blocks T n) := by
  have hNt := tendsto_natCast_atTop_atTop (R := ℝ) |>.comp (blocks_atTop hT)
  have hne (c : ℝ) : ∀ᵐ x ∂unitVol, x ≠ c := ae_restrict_of_ae (Measure.ae_ne volume c)
  filter_upwards [hne α, hne β, ae_Ioo] with x h1 h2 h0 hx
  have ha : 0 < x - α := sub_pos.mpr (hx.1.lt_of_ne' h1)
  have hb : 0 < β - x := sub_pos.mpr (hx.2.lt_of_ne h2)
  filter_upwards [(hNt.atTop_mul_const ha).eventually_ge_atTop 1,
    (hNt.atTop_mul_const hb).eventually_ge_atTop 1] with n h3 h4
  simp only [Function.comp] at h3 h4
  rw [innerBlocks, Finset.mem_Ico]
  constructor
  · refine Nat.ceil_le.mpr ?_
    linarith [Nat.lt_floor_add_one ((blocks T n:ℝ)*x)]
  · refine Nat.lt_of_succ_le (Nat.le_floor ?_)
    push_cast
    linarith [Nat.floor_le (mul_nonneg (Nat.cast_nonneg (α := ℝ) (blocks T n)) h0.1.le)]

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

/-- The average over the blocks inside [α,β]. -/
theorem mid_average (hT : 0 < T) (hk : 0 < k) (hβ : β ≤ 1) (hκ : 0 ≤ κ) :
    Tendsto (fun n : ℕ => (∑ J ∈ innerBlocks α β (blocks T n),
      min (blockRisk f n (blocks T n) (T*k) J) κ)/blocks T n) atTop
        (𝓝 (∫ x, (Icc α β).indicator (fun x => min (pointRisk f T k x) κ) x ∂unitVol)) := by
  classical
  have h1 := h.average hT hk (measurableSet_Icc (a := α) (b := β))
    (P := fun n J => J ∈ innerBlocks α β (blocks T n)) (K := κ) (ae_inner hT α β) hκ
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hN := blocks_pos hT hn
  have hN' : (0:ℝ) < blocks T n := by exact_mod_cast hN
  have h2 : ∑ J ∈ innerBlocks α β (blocks T n), min (blockRisk f n (blocks T n) (T*k) J) κ =
      ∑ J ∈ Finset.range (blocks T n), if J ∈ innerBlocks α β (blocks T n) then
        min (blockRisk f n (blocks T n) (T*k) J) κ else 0 := by
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr]
    intro J hJ
    have h3 : β*blocks T n ≤ blocks T n := mul_le_of_le_one_left hN'.le hβ
    exact Finset.mem_range.mpr ((Finset.mem_Ico.mp hJ).2.trans_le
      ((Nat.floor_le_floor h3).trans_eq (Nat.floor_natCast _)))
  rw [h2, ← step_integral _ hN]
  refine integral_congr_ae ?_
  filter_upwards [ae_Ioo] with x hx
  by_cases hxS : x ∈ Icc α β
  · rw [indicator_of_mem hxS]; congr
  · rw [indicator_of_notMem hxS, ite_eq_right]
    intro hJ
    obtain ⟨h3, h4⟩ := Finset.mem_Ico.mp hJ
    have h0 : 0 ≤ (blocks T n:ℝ)*x := mul_nonneg hN'.le hx.1.le
    have h5 := (Nat.ceil_le.mp h3).trans (Nat.floor_le h0)
    have h6 := (Nat.le_floor_iff' (Nat.succ_ne_zero _)).mp (Nat.succ_le_of_lt h4)
    push_cast at h6
    refine hxS ⟨?_, ?_⟩
    · exact le_of_mul_le_mul_right (h5.trans_eq (mul_comm _ _)) hN'
    · exact le_of_mul_le_mul_right (((mul_comm _ _).trans_lt
        (Nat.lt_floor_add_one _)).le.trans h6) hN'

end VDens
end OracleCount.JumpRisk
