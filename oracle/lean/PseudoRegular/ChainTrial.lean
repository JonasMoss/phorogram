module

public import PseudoRegular.LatticeChild
public import PseudoRegular.FinTrials
public import PseudoRegular.RobustBound
public import PseudoRegular.SubBridge
public import PseudoRegular.TrialAmplify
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

namespace ChainTrial

abbrev Frame (k M : ℕ) :=
  ChainRow k → (ℝ × ℝ) × (ChildIndex M → ℝ × ℝ)
abbrev Noise (k M : ℕ) := ChainRow k → ChildIndex M → Path

def frame (M : ℕ) (x : ChainPaths k) : Frame k M :=
  fun i => endpointData (leftTime M) (rightTime M) (x i)

def noise (M : ℕ) (x : ChainPaths k) : Noise k M :=
  fun i j => subBridge (leftTime M j) (childLen M) (x i)

variable (a b : ChainRow k → ℝ)

def shifted (w : ChainRow k → ℝ)
    (f : Frame k M) (i : ChainRow k) (v y : ℝ) : ℝ :=
  (y - v * (f i).1.2 + (1-v)*a i + v*b i - w i) / √(childLen M)

def childPaths (w : ChainRow k → ℝ) (t : ChainRow k → ChildIndex M)
    (f : Frame k M) (x : ChainPaths k) : ChainPaths k :=
  pinnedPaths
    (fun i => shifted a b w f i (leftTime M (t i)).val ((f i).2 (t i)).1)
    (fun i => shifted a b w f i (rightTime M (t i)).val ((f i).2 (t i)).2) x

theorem childPaths_cont (w : ChainRow k → ℝ) (t : ChainRow k → ChildIndex M) :
    Continuous (fun p : Frame k M × ChainPaths k => childPaths a b w t p.1 p.2) := by
  refine continuous_pi fun i => ContinuousMap.continuous_of_continuous_uncurry _ ?_
  simp only [childPaths,pinnedPaths,shifted,ContinuousMap.coe_mk]
  fun_prop

theorem reconstruct (hm : 1 ≤ M) (x : ChainPaths k)
    (w : ChainRow k → ℝ) (t : ChainRow k → ChildIndex M) (i : ChainRow k) (u : I) :
    bridgePaths a b x i (childTime hm (t i) u) =
    √(childLen M) * childPaths a b w t (frame M x) (fun j => noise M x j (t j)) i u + w i := by
  have hp := childLen_pos hm
  have he := subBridge_interpolation (x i) hp (rightTime_eq hm (t i))
    (t := childTime hm (t i) u) (u := u) rfl
  have ht : (childTime hm (t i) u).val =
      (leftTime M (t i)).val + childLen M * u.val := rfl
  simp only [bridgePaths,pinnedPaths,unitBridge,childPaths,frame,noise,endpointData,
    shifted,ContinuousMap.coe_mk,ht,rightTime_eq hm]
  rw [he]
  field_simp
  ring

variable {δ L p ε : ℝ}

def success (M : ℕ) (δ L ε : ℝ) : Set (Frame k M × Noise k M) :=
  {p | ∀ w ∈ shiftNet k M δ, ∃ t : ChainRow k → ChildIndex M,
    (fun i => ((t i).val:ℤ)) ∈ chainTrials k M ∧
    childPaths a b w t p.1 (fun i => p.2 i (t i)) ∈ chainRobust k δ L ε}

theorem success_meas : MeasurableSet (success a b M δ L ε) := by
  unfold success
  simp only [ofPred_forall, ofPred_exists, ofPred_and]
  refine MeasurableSet.biInter (shiftNet k M δ).countable_toSet fun w _ =>
    MeasurableSet.iUnion fun t => MeasurableSet.inter (MeasurableSet.const _) ?_
  exact chainRobust_closed.measurableSet.preimage
    ((childPaths_cont a b w t).measurable.comp (measurable_fst.prodMk
      (Measurable.of_eval fun i => (measurable_pi_apply (t i)).comp
        ((measurable_pi_apply i).comp measurable_snd))))

theorem success_lift (hm : 1 ≤ M) (hδ : 0 < δ) (hl : 0 ≤ L)
    (hl' : L ≤ δ * √(childLen M) / 2) {x : ChainPaths k}
    (hs : (frame M x,noise M x) ∈ success a b M δ L ε) :
    bridgePaths a b x ∈ chainRobust k δ L (√(childLen M)*ε) := by
  have hp := childLen_pos hm
  have hh := childLen_small hm
  have hr := sqrt_pos.mpr hp
  have ht : 4 / (128*(M:ℝ)) ≤ √(childLen M) := by
    rw [show 4 / (128*(M:ℝ)) = 4*childLen M by unfold childLen; ring]
    nlinarith [sq_sqrt hp.le]
  refine chainRobust_step (N := ↑(shiftNet k M δ)) hr
    (by rw [sq_sqrt hp.le]; linarith) hl hl' (shiftNet_cover hm hδ ht) ?_
  intro w hw
  obtain ⟨t,ht,hy⟩ := hs w hw
  exact ⟨latticeChild hm ht, _,hy,reconstruct a b hm x w t⟩

private theorem active_bound {r v w : ℝ} (hr : 0 < r) (hw : |w| ≤ r/2)
    (hv : |v| ≤ r/2) : |(v-w)/r| ≤ 1 := by
  rw [abs_div,abs_of_pos hr,div_le_iff₀ hr]
  exact (abs_sub v w).trans (by linarith)

theorem active_prob {μ : Measure Path} (hp : pinnedBound μ k δ L p ε)
    (hm : 1 ≤ M) (hδ : 0 < δ) (hδ' : δ ≤ √(childLen M)/2)
    {w : ChainRow k → ℝ} (hw : w ∈ shiftNet k M δ) {t : ChainRow k → ChildIndex M}
    {x : ChainPaths k} (hx : x ∈ tupleHit M a b (fun i => ((t i).val:ℤ))) :
    p ≤ (Measure.pi fun _ : ChainRow k => μ).real
      (childPaths a b w t (frame M x) ⁻¹' chainRobust k δ L ε) := by
  have hr := sqrt_pos.mpr (childLen_pos hm)
  unfold childPaths
  apply hp
  · intro i
    exact active_bound hr ((shiftNet_bound hm hδ hw i).trans hδ') (hx i (mem_univ _)).1
  · intro i
    exact active_bound hr ((shiftNet_bound hm hδ hw i).trans hδ') (hx i (mem_univ _)).2

end ChainTrial
end OracleCount.PseudoRegular
