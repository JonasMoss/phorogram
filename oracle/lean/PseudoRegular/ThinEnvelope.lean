module

public import PseudoRegular.AnalyticEnvelope
public import PseudoRegular.ThinLocal
public import PseudoRegular.ThinContinuity
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Set Filter Real TopologicalSpace
open scoped NNReal Topology
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

local notation "I" => unitInterval
local notation "Path" => C(I, ℝ)

variable {r upper : Bool} {N x η ε δ : ℝ} {X v : Path}

/-- Only an upper envelope for runs needs a Lipschitz restriction. -/
def thinAdmit (r upper : Bool) (η : ℝ) (v : Path) : Prop :=
  if r && upper then smallShift η v else ‖v‖ ≤ η

def thinEnv (r upper : Bool) (N η : ℝ) (X : Path) : ℝ :=
  if upper then ⨆ y : {v : Path // thinAdmit r upper η v}, thinLocal r N (X-y.val)
  else ⨅ y : {v : Path // thinAdmit r upper η v}, thinLocal r N (X-y.val)

def thinEnvMean (r upper : Bool) (N η x : ℝ) : ℝ :=
  ∫ X, thinEnv r upper N η (ContinuousMap.const I x + X) ∂unitBrownianLaw

def thinEnvCap (N : ℝ) : ℝ := (√N)⁻¹ * (N^3 * (1/12 + 1/N^3))

theorem thinAdmit_closed (r upper : Bool) (η : ℝ) : IsClosed {v : Path | thinAdmit r upper η v} := by
  unfold thinAdmit
  by_cases h : (r && upper) = true
  · simpa only [h,ite_true] using smallShift_closed η
  simp only [h]
  exact isClosed_le continuous_norm continuous_const

theorem thinAdmit_zero (r upper : Bool) (hη : 0 ≤ η) : thinAdmit r upper η 0 := by
  unfold thinAdmit
  split
  · exact smallShift_zero hη
  simpa using hη

theorem thinAdmit.norm_le (h : thinAdmit r upper η v) : ‖v‖ ≤ η := by
  unfold thinAdmit at h
  split at h
  · refine (ContinuousMap.norm_le _ ((abs_nonneg _).trans (h.1 0))).mpr fun t => ?_
    rw [Real.norm_eq_abs]
    exact h.1 t
  exact h

theorem thinEnv_aemeasurable (r upper : Bool) (hN : 0 < N) (hη : 0 ≤ η)
    (μ : Measure Path) [SFinite μ] : AEMeasurable (thinEnv r upper N η) μ := by
  let S := {v : Path | thinAdmit r upper η v}
  have hs : MeasurableSet S := (thinAdmit_closed _ _ _).measurableSet
  have hn : S.Nonempty := ⟨0,thinAdmit_zero _ _ hη⟩
  have hm : Measurable (fun p : Path × Path => thinLocal r N (p.1-p.2)) :=
    (thinLocal_meas r hN).comp (measurable_fst.sub measurable_snd)
  unfold thinEnv
  by_cases hu : upper = true
  · simp only [hu, ite_true] at *
    refine analytic_iSup_aemeasurable hs hn hm (fun x => ⟨thinEnvCap N,?_⟩) μ
    rintro _ ⟨y,rfl⟩
    exact thinLocal_le r hN _
  simp only [hu]
  refine analytic_iInf_aemeasurable hs hn hm (fun x => ⟨0,?_⟩) μ
  rintro _ ⟨y,rfl⟩
  exact thinLocal_nonneg r hN _

theorem thinEnv_shift_aemeasurable (r upper : Bool) (hN : 0 < N) (hη : 0 ≤ η)
    (x : ℝ) (μ : Measure Path) [SFinite μ] :
    AEMeasurable (fun X => thinEnv r upper N η (ContinuousMap.const I x + X)) μ := by
  let f : Path → Path := fun X => ContinuousMap.const I x + X
  have hf : Measurable f := measurable_const.add measurable_id
  exact (thinEnv_aemeasurable r upper hN hη (μ.map f)).comp_measurable hf

theorem thinEnv_le {b : ℝ} (hN : 0 < N) (hη : 0 ≤ η)
    (h0 : thinLocal r N X ≤ b)
    (h : upper = true → ∀ v, thinAdmit r upper η v → thinLocal r N (X-v) ≤ b) :
    thinEnv r upper N η X ≤ b := by
  let T := {v : Path // thinAdmit r upper η v}
  let z : T := ⟨0,thinAdmit_zero _ _ hη⟩
  have : Nonempty T := ⟨z⟩
  unfold thinEnv
  split
  · next hu => exact ciSup_le fun v => h hu v.val v.property
  refine (ciInf_le (f := fun y : T => thinLocal r N (X-y.val)) ⟨0,?_⟩ z).trans ?_
  · rintro _ ⟨y,rfl⟩
    exact thinLocal_nonneg r hN _
  simpa [z] using h0

theorem le_thinEnv {b : ℝ} (hN : 0 < N) (hη : 0 ≤ η)
    (h0 : b ≤ thinLocal r N X)
    (h : upper = false → ∀ v, thinAdmit r upper η v → b ≤ thinLocal r N (X-v)) :
    b ≤ thinEnv r upper N η X := by
  let T := {v : Path // thinAdmit r upper η v}
  let z : T := ⟨0,thinAdmit_zero _ _ hη⟩
  have : Nonempty T := ⟨z⟩
  cases upper
  · exact le_ciInf fun v => h rfl v.val v.property
  refine le_trans ?_ (le_ciSup (f := fun y : T => thinLocal r N (X-y.val)) ⟨thinEnvCap N,?_⟩ z)
  · simpa [z] using h0
  rintro _ ⟨y,rfl⟩
  exact thinLocal_le r hN _

theorem thinEnv_nonneg (r upper : Bool) (hN : 0 < N) (hη : 0 ≤ η) (X : Path) :
    0 ≤ thinEnv r upper N η X :=
  le_thinEnv hN hη (thinLocal_nonneg r hN _) fun _ _ _ => thinLocal_nonneg r hN _

theorem thinEnv_le_cap (r upper : Bool) (hN : 0 < N) (hη : 0 ≤ η) (X : Path) :
    thinEnv r upper N η X ≤ thinEnvCap N :=
  thinEnv_le hN hη (thinLocal_le r hN _) fun _ _ _ => thinLocal_le r hN _

theorem thinLocal_vanish (r : Bool) (hN : 0 < N) (hx : ‖X‖ < |x|) :
    thinLocal r N (ContinuousMap.const I x + X) = 0 := by
  have he : pathZeros (ContinuousMap.const I x + X) = ∅ := by
    refine eq_empty_of_forall_notMem ?_
    rintro _ ⟨u,hu,rfl⟩
    change x + X u = 0 at hu
    have ht := X.norm_coe_le_norm u
    rw [Real.norm_eq_abs,show X u = -x by linarith,abs_neg] at ht
    exact hx.not_ge ht
  rw [thinLocal,he,thinCost_subsingleton r (by positivity) subsingleton_empty,mul_zero,mul_zero]

theorem thinEnv_vanish (r upper : Bool) (hN : 0 < N) (hη : 0 ≤ η) (hx : ‖X‖+η < |x|) :
    thinEnv r upper N η (ContinuousMap.const I x + X) = 0 := by
  refine le_antisymm (thinEnv_le hN hη (thinLocal_vanish r hN
    ((le_add_of_nonneg_right hη).trans_lt hx)).le ?_) (thinEnv_nonneg _ _ hN hη _)
  intro _ v hv
  rw [add_sub_assoc]
  exact (thinLocal_vanish r hN (((norm_sub_le X v).trans
    (add_le_add_right hv.norm_le _)).trans_lt hx)).le

theorem thinEnv_shift_integrable (r upper : Bool) (hN : 0 < N) (hη : 0 ≤ η)
    (x : ℝ) (μ : Measure Path) [IsFiniteMeasure μ] :
    Integrable (fun X => thinEnv r upper N η (ContinuousMap.const I x + X)) μ := by
  refine (integrable_const (thinEnvCap N)).mono'
    (thinEnv_shift_aemeasurable r upper hN hη x μ).aestronglyMeasurable ?_
  filter_upwards with X
  rw [Real.norm_of_nonneg (thinEnv_nonneg _ _ hN hη _)]
  exact thinEnv_le_cap _ _ hN hη _

end OracleCount.PseudoRegular
