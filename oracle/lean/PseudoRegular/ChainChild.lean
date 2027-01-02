module

public import PseudoRegular.ChainRobust
import Mathlib.Tactic

open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal NNReal Pointwise
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

local notation "I" => unitInterval
variable {k : ℕ}

variable {b L ε r : ℝ}

/-- Each component runs in a child interval of length r².
The centers satisfy the same midpoint equations as the desired times. -/
structure ChainChild (k : ℕ) (r : ℝ) where
  atTime : ChainRow k → C(unitInterval,unitInterval)
  center : ChainRow k → I
  mid : midpointTimes center
  central : ∀ i, |(center i).val - 1/2| ≤ 1/16
  formula : ∀ i u, (atTime i u).val = (center i).val + r^2 * (u.val - 1/2)

namespace ChainChild
variable (c : ChainChild k r)

theorem lift_times (hr : r^2 ≤ 1/2) {u : ChainRow k → I} (hu : u ∈ centralTimes k) :
    (fun i => c.atTime i (u i)) ∈ centralTimes k := by
  constructor
  · intro j
    simp only [c.formula]
    linear_combination (c.mid j) + r^2 * (hu.1 j)
  intro i
  rw [c.formula, add_sub_right_comm]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_nonneg (sq_nonneg r)]
  nlinarith [c.central i, mul_le_mul_of_nonneg_left (hu.2 i) (sq_nonneg r)]

def residual (v : ChainPaths k) (a : ChainRow k → ℝ) : ChainPaths k :=
  fun i => ⟨fun u => (v i (c.atTime i u) - a i) / r, by fun_prop⟩

theorem residual_permitted (hr : 0 < r) (hr1 : r ≤ 1) (hl : 0 ≤ L) (hb : L ≤ b*r/2)
    {v : ChainPaths k} (hv : permittedShift b L v)
    {a : ChainRow k → ℝ} (ha : ∀ i, |v i 0 - a i| ≤ b*r/2) :
    permittedShift b L (c.residual v a) := by
  intro i
  constructor
  · intro u
    change |(v i (c.atTime i u) - a i) / r| ≤ b
    rw [abs_div,abs_of_pos hr,div_le_iff₀ hr]
    have ht := (hv i).2 (c.atTime i u) 0
    rw [show (0:I).val = 0 by rfl,sub_zero,abs_of_nonneg (c.atTime i u).property.1] at ht
    refine (abs_sub_le _ (v i 0) _).trans ?_
    linarith [ha i,mul_le_mul_of_nonneg_left (c.atTime i u).property.2 hl]
  intro u w
  change |(v i (c.atTime i u) - a i)/r - (v i (c.atTime i w) - a i)/r| ≤ _
  rw [← sub_div,sub_sub_sub_cancel_right,abs_div,abs_of_pos hr,div_le_iff₀ hr]
  refine ((hv i).2 _ _).trans ?_
  rw [c.formula,c.formula,add_sub_add_left_eq_sub,← mul_sub,sub_sub_sub_cancel_right,
    abs_mul,abs_of_nonneg (sq_nonneg _)]
  nlinarith [mul_le_mul_of_nonneg_left (show r^2 ≤ r by nlinarith)
    (mul_nonneg hl (abs_nonneg (u.val-w.val)))]

end ChainChild

/-- Each net point may choose a different child. Matching at the parent
reference time makes the net valid for every possible child. -/
theorem chainRobust_step (hr : 0 < r) (hr1 : r^2 ≤ 1/2) (hl : 0 ≤ L) (hb : L ≤ b*r/2)
    {X : ChainPaths k} {N : Set (ChainRow k → ℝ)}
    (hn : ∀ w : ChainRow k → ℝ, (∀ i, |w i| ≤ b) → ∃ a ∈ N, ∀ i, |w i - a i| ≤ b*r/2)
    (hs : ∀ a ∈ N, ∃ (c : ChainChild k r) (Y : ChainPaths k),
      Y ∈ chainRobust k b L ε ∧ ∀ i u, X i (c.atTime i u) = r * Y i u + a i) :
    X ∈ chainRobust k b L (r * ε) := by
  intro v hv
  obtain ⟨a,ha,he⟩ := hn (fun i => v i 0) (fun i => (hv i).1 0)
  obtain ⟨c,Y,hy,hy'⟩ := hs a ha
  obtain ⟨u,hu,hu'⟩ := hy _ (c.residual_permitted hr (by nlinarith) hl hb hv he)
  refine ⟨_, c.lift_times hr1 hu,fun i => ?_⟩
  have ht := mul_le_mul_of_nonneg_left (hu' i) hr.le
  have ht2 := (abs_mul r (Y i (u i) - c.residual v a i (u i))).le.trans (by rw [abs_of_pos hr]; exact ht : _ ≤ r * ε)
  rw [hy']
  apply le_trans _ ht2
  apply le_of_eq
  congr 1
  simp only [ChainChild.residual,ContinuousMap.coe_mk]
  field_simp
  ring

end OracleCount.PseudoRegular
