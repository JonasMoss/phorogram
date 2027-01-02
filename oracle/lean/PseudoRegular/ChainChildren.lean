module

public import PseudoRegular.ChainMoments
public import PseudoRegular.BridgeLowerHit
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Set Filter Real
open scoped NNReal
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

local notation "I" => unitInterval
local notation "Path" => C(I, ℝ)

def childLen (M : ℕ) : ℝ := 1/(128*M:ℝ)
def childCenter (M : ℕ) (j : ℤ) : ℝ := 1/2 + j/(32*M:ℝ)
def childLeft (M : ℕ) (j : ℤ) : I :=
  Set.projIcc 0 1 zero_le_one (childCenter M j - childLen M / 2)
def childRight (M : ℕ) (j : ℤ) : I :=
  Set.projIcc 0 1 zero_le_one (childCenter M j + childLen M / 2)
def childHit (M : ℕ) (j : ℤ) (a b : ℝ) : Set Path :=
  bridgeHit a b (childLeft M j) (childRight M j) (√(childLen M)/2)

variable {M : ℕ} {j l : ℤ}

theorem childLen_pos (hm : 1 ≤ M) : 0 < childLen M := by
  unfold childLen
  have : 0 < M := hm
  positivity

theorem childLen_small (hm : 1 ≤ M) : childLen M ≤ 1/128 := by
  unfold childLen
  have : 1 ≤ (M:ℝ) := by exact_mod_cast hm
  gcongr
  linarith

theorem childCenter_bounds (hm : 1 ≤ M) (hj : 0 ≤ j ∧ j ≤ 2 * M) :
    1/2 ≤ childCenter M j ∧ childCenter M j ≤ 9/16 := by
  have h : 0 < M := hm
  have h' : (j:ℝ) ≤ 2 * M := by exact_mod_cast hj.2
  have h'' := hj.1
  unfold childCenter
  constructor
  · exact le_add_of_nonneg_right (by positivity)
  · have ht : (j:ℝ) / (32*M:ℝ) ≤ 1/16 := (div_le_iff₀ (by positivity)).mpr (by linarith)
    linarith

theorem childLeft_val (hm : 1 ≤ M) (hj : 0 ≤ j ∧ j ≤ 2 * M) :
    (childLeft M j).val = childCenter M j - childLen M / 2 := by
  obtain ⟨h1,h2⟩ := childCenter_bounds hm hj
  exact congrArg Subtype.val (Set.projIcc_of_mem zero_le_one (show childCenter M j - childLen M / 2 ∈ I from
    ⟨by linarith [childLen_small hm],by linarith [childLen_pos hm]⟩))

theorem childRight_val (hm : 1 ≤ M) (hj : 0 ≤ j ∧ j ≤ 2 * M) :
    (childRight M j).val = childCenter M j + childLen M / 2 := by
  obtain ⟨h1,h2⟩ := childCenter_bounds hm hj
  exact congrArg Subtype.val (Set.projIcc_of_mem zero_le_one (show childCenter M j + childLen M / 2 ∈ I from
    ⟨by linarith [childLen_pos hm],by linarith [childLen_small hm]⟩))

theorem child_bounds (hm : 1 ≤ M) (hj : 0 ≤ j ∧ j ≤ 2*M) :
    1/4 ≤ (childLeft M j).val ∧ childLeft M j < childRight M j ∧
    (childRight M j).val ≤ 3/4 ∧ (childRight M j).val - (childLeft M j).val = childLen M := by
  rw [← Subtype.coe_lt_coe,childRight_val hm hj,childLeft_val hm hj]
  obtain ⟨h1,h2⟩ := childCenter_bounds hm hj
  refine ⟨?_,?_,?_,?_⟩ <;> linarith [childLen_pos hm,childLen_small hm]

theorem child_gap (hm : 1 ≤ M) (hj : 0 ≤ j ∧ j ≤ 2*M) (hl : 0 ≤ l ∧ l ≤ 2*M) :
    (childLeft M l).val - (childLeft M j).val = 4 * (l-j:ℝ) * childLen M := by
  rw [childLeft_val hm hl,childLeft_val hm hj]
  unfold childCenter childLen
  have : 0 < M := hm
  field_simp
  ring

theorem child_separated (hm : 1 ≤ M) (hj : 0 ≤ j ∧ j ≤ 2*M) (hl : 0 ≤ l ∧ l ≤ 2*M)
    (hjl : j < l) : childRight M j < childLeft M l := by
  have h1 : 1 ≤ (l-j:ℝ) := by exact_mod_cast (show (1:ℤ) ≤ l-j by omega)
  have h2 := childLen_pos hm
  rw [← Subtype.coe_lt_coe]
  nlinarith [(child_bounds hm hj).2.2.2,child_gap hm hj hl]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
  {a b : ℝ}

theorem childHit_meas (M : ℕ) (j : ℤ) (a b : ℝ) : MeasurableSet (childHit M j a b) :=
  bridgeHit_meas _ _ _ _ _

theorem child_sqrt (_hm : 1 ≤ M) : √(childLen M) = 1 / √128 / √M := by
  rw [childLen,Real.sqrt_div (by norm_num), Real.sqrt_one,Real.sqrt_mul (by norm_num),div_div]

theorem childHit_lower (h : IsBrownianReal W P) (hm : 1 ≤ M) (hj : 0 ≤ j ∧ j ≤ 2*M)
    (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
    (bridgeFloor^2/4/√128) / √M ≤ (P.map (windowMk h 0 1)).real (childHit M j a b) := by
  obtain ⟨h1,h2,h3,h4⟩ := child_bounds hm hj
  have ht := bridgeHit_lower h ha hb h1 h2 h3
  rw [h4,child_sqrt hm] at ht
  unfold childHit
  rw [child_sqrt hm]
  convert ht using 1
  ring

private theorem childHit_lt (h : IsBrownianReal W P) (hm : 1 ≤ M)
    (hj : 0 ≤ j ∧ j ≤ 2*M) (hl : 0 ≤ l ∧ l ≤ 2*M) (hjl : j < l) (a b : ℝ) :
    (P.map (windowMk h 0 1)).real (childHit M j a b ∩ childHit M l a b) ≤
      (32/√M) * (((j-l).natAbs:ℝ)+1)^(-(1/2):ℝ) := by
  have := (h.hasLaw_eval 0).isProbabilityMeasure
  have h1 := (child_bounds hm hj).1
  have h2 : childLeft M j < childLeft M l :=
    lt_trans (child_bounds hm hj).2.1 (child_separated hm hj hl hjl)
  have h3 : (childLeft M l).val ≤ 3/4 :=
    le_trans (le_of_lt (show (childLeft M l).val < _ from (child_bounds hm hl).2.1))
      (child_bounds hm hl).2.2.1
  have hs : childHit M j a b ∩ childHit M l a b ⊆
      bridgeHit a b (childLeft M j) (childLeft M l) (√(childLen M)/2) :=
    fun _ hx => ⟨hx.1.1,hx.2.1⟩
  refine (measureReal_mono hs).trans ((bridgeHit_upper h a b h1 h2 h3 (by positivity)).trans ?_)
  have h0 : 0 < M := hm
  have hp := childLen_pos hm
  have hu : (((j-l).natAbs:ℝ)+1)*childLen M ≤ (childLeft M l).val-(childLeft M j).val := by
    rw [child_gap hm hj hl]
    apply mul_le_mul_of_nonneg_right _ hp.le
    have h₁ : (((j-l).natAbs:ℤ):ℝ)+1 ≤ ((4 * (l-j):ℤ):ℝ) := by
      rw [← Int.cast_one (R := ℝ), ← Int.cast_add,Int.cast_le]
      omega
    rw [Int.cast_natCast,Int.cast_mul,Int.cast_sub,Int.cast_ofNat] at h₁
    exact h₁
  rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow]
  refine (div_le_div_of_nonneg_left (by positivity) (by positivity)
    (Real.sqrt_le_sqrt hu)).trans ?_
  rw [Real.sqrt_mul (by positivity)]
  have he : √(childLen M) ≤ 1/√M := by
    rw [child_sqrt hm]
    gcongr
    exact div_le_self (by norm_num) (by norm_num)
  field_simp at he ⊢
  linarith

theorem childHit_joint (h : IsBrownianReal W P) (hm : 1 ≤ M)
    (hj : 0 ≤ j ∧ j ≤ 2*M) (hl : 0 ≤ l ∧ l ≤ 2*M) (a b : ℝ) :
    (P.map (windowMk h 0 1)).real (childHit M j a b ∩ childHit M l a b) ≤
      (32/√M) * (((j-l).natAbs:ℝ)+1)^(-(1/2):ℝ) := by
  rcases lt_trichotomy j l with hlt | rfl | hgt
  · exact childHit_lt h hm hj hl hlt a b
  · have := (h.hasLaw_eval 0).isProbabilityMeasure
    have hh := child_bounds hm hj
    have hw : (childLeft M j).val ≤ 3/4 :=
      le_trans (le_of_lt (show (childLeft M j).val < _ from hh.2.1)) hh.2.2.1
    simp only [inter_self,sub_self, Int.natAbs_zero, Nat.cast_zero, zero_add, Real.one_rpow,mul_one]
    have hs : childHit M j a b ⊆ {x | |bridgeLevel a b x (childLeft M j)| ≤ √(childLen M)/2} :=
      fun _ hx => hx.1
    refine (measureReal_mono hs).trans ((bridgePoint_upper h a b hh.1 hw (by positivity)).trans ?_)
    have h0 : 0 < M := hm
    rw [child_sqrt hm]
    field_simp
    nlinarith [show 1 ≤ √128 by norm_num]
  · rw [inter_comm,show (j-l).natAbs = (l-j).natAbs by omega]
    exact childHit_lt h hm hl hj hgt a b

end OracleCount.PseudoRegular
