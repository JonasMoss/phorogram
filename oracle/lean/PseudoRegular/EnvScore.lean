module

public import PseudoRegular.ThinEnvelopeEstimate
public import PseudoRegular.BlockScore
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Set Filter Real TopologicalSpace
open scoped NNReal Topology
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

local notation "I" => unitInterval
local notation "Path" => C(I, ℝ)

variable {r upper : Bool} {N x η ε δ : ℝ} {X v : Path}

def envScore (r upper : Bool) (N η x : ℝ) (X : Path) : ℝ :=
  thinEnv r upper N η (ContinuousMap.const I x + X)

def visitScore (x : ℝ) (X : Path) : ℝ :=
  if |x| ≤ ‖X‖ + 1 then 1 else 0

theorem envScore_blockScore (r upper : Bool) (hN : 0 < N) (hη : 0 < η) (hη' : η ≤ 1) :
    BlockScore (envScore r upper N η) (max 1 (thinEnvCap N)) where
  pos := le_max_left _ _
  meas z := thinEnv_shift_aemeasurable _ _ hN hη.le z _
  bound _ _ := ⟨thinEnv_nonneg _ _ hN hη.le _, (thinEnv_le_cap _ _ hN hη.le _).trans
    (le_max_right _ _)⟩
  far _ _ he := thinEnv_vanish _ _ hN hη.le ((add_le_add_right hη' _).trans_lt he)

theorem visitScore_blockScore : BlockScore visitScore 1 where
  pos := le_rfl
  meas z := (Measurable.ite
    (measurableSet_le measurable_const (measurable_id.norm.add_const _))
    measurable_const measurable_const).aemeasurable
  bound z w := by unfold visitScore; split <;> simp
  far z w he := by simp [visitScore,he.not_ge]

theorem thinEnv_upper_admit (hN : 0 < N) (hv : thinAdmit r true η v) :
    thinLocal r N (X-v) ≤ thinEnv r true N η X := by
  refine le_ciSup (f := fun y : {v : Path // thinAdmit r true η v} => thinLocal r N (X-y.val))
    ⟨thinEnvCap N,?_⟩ ⟨v,hv⟩
  rintro _ ⟨v,rfl⟩
  exact thinLocal_le _ hN _

theorem thinEnv_lower_admit (hN : 0 < N) (hv : ‖v‖ ≤ η) :
    thinEnv r false N η X ≤ thinLocal r N (X-v) := by
  have ha : thinAdmit r false η v := by simpa [thinAdmit] using hv
  refine ciInf_le (f := fun y : {v : Path // thinAdmit r false η v} => thinLocal r N (X-y.val))
    ⟨0,?_⟩ ⟨v,ha⟩
  rintro _ ⟨v,rfl⟩
  exact thinLocal_nonneg _ hN _

theorem visitScore_bound (hv : ‖v‖ ≤ 1) :
    thinVisit (pathZeros (ContinuousMap.const I x + X - v)) ≤ visitScore x X := by
  by_cases hx : |x| ≤ ‖X‖+1
  · rw [visitScore,ite_eq_left hx]
    exact thinVisit_le_one _
  have h0 : pathZeros (ContinuousMap.const I x + X - v) = ∅ := by
    refine eq_empty_of_forall_notMem ?_
    rintro _ ⟨t,ht,rfl⟩
    change x + X t - v t = 0 at ht
    have h1 := X.norm_coe_le_norm t
    have h2 := v.norm_coe_le_norm t
    rw [Real.norm_eq_abs,abs_le] at h1 h2
    exact hx (abs_le.mpr (by constructor <;> linarith))
  simp [thinVisit,h0,visitScore,hx]

end OracleCount.PseudoRegular
