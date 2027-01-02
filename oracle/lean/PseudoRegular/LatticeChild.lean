module

public import PseudoRegular.ChainChildren
public import PseudoRegular.ShiftNet
import Mathlib.Tactic

open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal NNReal Pointwise
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

open Real
local notation "I" => unitInterval
local notation "Path" => C(unitInterval, ℝ)
variable {k M : ℕ}


abbrev ChildIndex (M : ℕ) := Fin (2*M+1)

def leftTime (M : ℕ) (j : ChildIndex M) := childLeft M j.val
def rightTime (M : ℕ) (j : ChildIndex M) := childRight M j.val

theorem childIndex_bounds (j : ChildIndex M) : 0 ≤ (j.val : ℤ) ∧ (j.val : ℤ) ≤ 2*M := by
  unfold ChildIndex at j
  omega

theorem rightTime_eq (hm : 1 ≤ M) (j : ChildIndex M) :
    (rightTime M j).val = (leftTime M j).val + childLen M := by
  have h := (child_bounds hm (childIndex_bounds j)).2.2.2
  unfold rightTime leftTime
  linarith

theorem child_disjoint (hm : 1 ≤ M) (i j : ChildIndex M) (hij : i ≠ j) :
    rightTime M i ≤ leftTime M j ∨ rightTime M j ≤ leftTime M i := by
  rcases lt_or_gt_of_ne hij with hl|hl
  · exact Or.inl (child_separated hm (childIndex_bounds i) (childIndex_bounds j)
      (Int.ofNat_lt.mpr hl)).le
  exact Or.inr (child_separated hm (childIndex_bounds j) (childIndex_bounds i)
    (Int.ofNat_lt.mpr hl)).le

def childTime (hm : 1 ≤ M) (j : ChildIndex M) : C(I,I) :=
  ⟨fun u => ⟨(leftTime M j).val + childLen M * u.val,by
    have hh := childLen_pos hm
    exact ⟨add_nonneg (leftTime M j).property.1 (mul_nonneg hh.le u.property.1),
      by linarith [mul_le_of_le_one_right hh.le u.property.2, rightTime_eq hm j,
        (rightTime M j).property.2]⟩⟩,by fun_prop⟩

def tileCenter (hm : 1 ≤ M) (j : ChildIndex M) : I :=
  ⟨childCenter M j.val, by
    obtain ⟨h1,h2⟩ := childCenter_bounds hm (childIndex_bounds j)
    exact ⟨by linarith,by linarith⟩⟩

def latticeChild (hm : 1 ≤ M) {t : ChainRow k → ChildIndex M}
    (ht : (fun i => ((t i).val:ℤ)) ∈ chainTrials k M) : ChainChild k (√(childLen M)) where
  atTime i := childTime hm (t i)
  center i := tileCenter hm (t i)
  mid := by
    obtain ⟨x,_,he⟩ := Finset.mem_image.mp ht
    intro j
    simp only [tileCenter,childCenter,← show ∀ i, doubledRow x i = ((t i).val:ℤ)
      from fun i => congrFun he i,doubledRow]
    push_cast
    ring
  central i := by
    obtain ⟨h1,h2⟩ := childCenter_bounds hm (childIndex_bounds (t i))
    simp only [tileCenter,abs_le]
    constructor <;> linarith
  formula i u := by
    simp only [childTime,ContinuousMap.coe_mk,leftTime,childLeft_val hm (childIndex_bounds (t i)),
      tileCenter,Real.sq_sqrt (childLen_pos hm).le]
    ring

end OracleCount.PseudoRegular
