module

public import HaarRisk.KnotThreshold
public import HaarRisk.KnotScalar
public import HaarRisk.KnotCubic
import Mathlib.Tactic

/-! Integrate the one-dimensional identities of oracle/notes/knot-stein.md,
"A random common refinement" and "Keeping a fraction of the width cost",
over the other coordinates. -/

noncomputable section
@[expose] public section
namespace OracleCount.Knot.Menu
open MeasureTheory ProbabilityTheory Set Real

variable {ι : Type} [DecidableEq ι] (M : Menu ι)

/-- Change in realised loss when the selected fit uses a split. -/
def pay (i : ι) (z : ι → ℝ) : ℝ :=
  if M.deficit z i = 0 then z i ^ 2 - M.μ i ^ 2 else 0

/-- Contribution of the split to the nonnegative correction in (2). -/
def correction (i : ι) (z : ι → ℝ) : ℝ :=
  M.μ i ^ 2 * M.deficit z i * exp (-(M.deficit z i))

def credit (i : ι) (z : ι → ℝ) : ℝ :=
  (1 - M.μ i ^ 2 + M.μ i ^ 2 * M.deficit z i) * exp (-(M.deficit z i))

/-- The term in (5), augmented by the allowance for an included split.
Here b is the square root of a in (4). -/
def reserve (b : ℝ) (i : ι) (z : ι → ℝ) : ℝ :=
  if M.deficit z i = 0 then 8*b^3 else exp (-(M.deficit z i)) *
    (M.μ i ^ 2 * M.deficit z i - b^2 * (M.μ i ^ 2-1))

variable [Fintype ι]

theorem event (i : ι) : MeasurableSet {z | M.deficit z i = 0} :=
  (isClosed_eq (M.continuous_deficit i) continuous_const).measurableSet

theorem pay_int (i : ι) : Integrable (M.pay i) (law ι) :=
  ((coordinate_int i).sub (integrable_const _)).indicator (M.event i)

theorem weight_int (i : ι) :
    Integrable (fun z => exp (-(M.deficit z i))) (law ι) := by
  refine (integrable_const (1:ℝ)).mono' (M.continuous_deficit i).neg.rexp.aestronglyMeasurable ?_
  filter_upwards with z
  rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
  exact exp_le_one_iff.mpr (neg_nonpos.mpr (M.deficit_nonneg z i))

theorem correction_int (i : ι) : Integrable (M.correction i) (law ι) := by
  have h : Integrable (fun z => M.deficit z i * exp (-(M.deficit z i))) (law ι) := by
    have hc := M.continuous_deficit i
    refine (integrable_const (1:ℝ)).mono' (hc.mul hc.neg.rexp).aestronglyMeasurable ?_
    filter_upwards with z
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (M.deficit_nonneg z i) (exp_pos _).le),
      Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
    linarith [Real.add_one_le_exp (M.deficit z i)]
  unfold correction
  simpa only [mul_assoc] using h.const_mul (M.μ i ^ 2)

theorem credit_int (i : ι) : Integrable (M.credit i) (law ι) := by
  unfold credit
  simp only [add_mul]
  exact ((M.weight_int i).const_mul _).add (M.correction_int i)

theorem reserve_int (b : ℝ) (i : ι) : Integrable (M.reserve b i) (law ι) := by
  have h := ((M.correction_int i).sub ((M.weight_int i).const_mul (b^2*(M.μ i ^ 2-1))))
  refine (((integrable_const (8*b^3)).indicator (M.event i)).add
    (h.indicator (M.event i).compl)).congr ?_
  filter_upwards with z
  simp only [indicator, mem_ofPred_eq, mem_compl_iff, reserve, correction, Pi.add_apply, Pi.sub_apply]
  split_ifs <;> ring

private theorem gap_zero (μ t x : ℝ) : gap μ t x = 0 ↔ t ≤ (μ+x)^2 := by
  rw [gap, max_eq_left_iff]
  constructor <;> intro h <;> linarith

theorem pay_eq_credit (i : ι) :
    (∫ z, M.pay i z ∂law ι) = ∫ z, M.credit i z ∂law ι := by
  rw [slice_integral i (M.pay_int i), slice_integral i (M.credit_int i)]
  apply integral_congr_ae
  filter_upwards with z
  simp only [pay, credit, deficit_update, gap_zero, Function.update_self]
  exact scalar_identity _ _

theorem reserve_nonneg (b : ℝ) (hb : 0 < b) (hb' : b ≤ 1/16) (i : ι) :
    0 ≤ ∫ z, M.reserve b i z ∂law ι := by
  rw [slice_integral i (M.reserve_int b i)]
  apply integral_nonneg
  intro z
  simp only [reserve, deficit_update, gap_zero, Pi.zero_apply]
  exact scalar_cubic _ _ _ hb hb'

end OracleCount.Knot.Menu
