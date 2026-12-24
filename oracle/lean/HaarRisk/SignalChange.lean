module

public import HaarRisk.BridgeShift
import GeneralPilot.Interpolate
import Mathlib.Tactic

/-! Changing the signal affects the root cost only through its derivative.
The primitive B is shared and needs no regularity assumption. -/

open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.HaarRisk
open SharpRisk GeneralPilot
variable {f u g v : ℝ → ℝ} {η b l r y z : ℝ} {T : Tree}

private theorem diff_sq (hf : SobolevSignal f g) (hu : SobolevSignal u v) (l r : ℝ) :
    IntervalIntegrable (fun x => (g x-v x)^2) volume l r :=
  sub_sq_integrable (hf.int l r) (hf.sq l r) (hu.int l r) (hu.sq l r)

theorem SobolevSignal.sub (hf : SobolevSignal f g) (hu : SobolevSignal u v) :
    SobolevSignal (fun x => f x-u x) (fun x => g x-v x) := by
  refine ⟨hf.cont.sub hu.cont,fun a b => (hf.int a b).sub (hu.int a b),diff_sq hf hu,?_⟩
  intro a b
  rw [intervalIntegral.integral_sub (hf.int a b) (hu.int a b),← hf.ftc,← hu.ftc]
  ring

/-- Compare against the old mean shifted by the signal difference at l. -/
private theorem compare_bias (hf : SobolevSignal f g) (hu : SobolevSignal u v) (hlr : l < r)
    (hw : r-l ≤ b) (hy : 0 < y) (hz : 0 < z) :
    y*z*bias f l r ≤ (y+z)*z*bias u l r + (y+z)*y*b^2*(∫ x in l..r, (g x-v x)^2) := by
  let E := ∫ x in l..r, (g x-v x)^2
  have he : 0 ≤ E := intervalIntegral.integral_nonneg_of_forall hlr.le fun _ => sq_nonneg _
  have hd (x) (hx : x ∈ Icc l r) : (f x-f l-(u x-u l))^2 ≤ (r-l)*E := by
    rw [show f x-f l-(u x-u l) = (f x-u x)-(f l-u l) by ring]
    exact (hf.sub hu).incr_sq hx
  let c := (prim u r - prim u l)/(r-l)
  let d := c + f l - u l
  have h₁ : IntervalIntegrable (fun x => (d-f x)^2) volume l r :=
    ((continuous_const.sub hf.cont).pow 2).intervalIntegrable l r
  have h₂ : IntervalIntegrable (fun x => (u x-c)^2) volume l r :=
    ((hu.cont.sub continuous_const).pow 2).intervalIntegrable l r
  have hi : (∫ x in l..r, y*z*(d-f x)^2) ≤
      ∫ x in l..r, (y+z)*z*(u x-c)^2 + (y+z)*y*(r-l)*E := by
    apply intervalIntegral.integral_mono_on hlr.le (h₁.const_mul _)
      ((h₂.const_mul _).add intervalIntegrable_const)
    intro x hx
    have h := mul_le_mul_of_nonneg_left (hd x hx) (show 0 ≤ (y+z)*y by positivity)
    unfold d
    linarith only [h,sq_nonneg (z*(u x-c)-y*(f x-f l-(u x-u l)))]
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add (h₂.const_mul _)
    intervalIntegrable_const, intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
    smul_eq_mul] at hi
  refine (mul_le_mul_of_nonneg_left (bias_le hf.cont hlr.le d) (by positivity : 0 ≤ y*z)).trans
    (hi.trans (add_le_add le_rfl ?_))
  have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sub_nonneg.mpr hlr.le) hw 2)
    (show 0 ≤ (y+z)*y*E by positivity)
  change _ ≤ (y+z)*y*b^2*E
  linarith only [h]

private theorem weighted_signal (hf : SobolevSignal f g) (hu : SobolevSignal u v) (B : ℝ → ℝ) (m : ℝ)
    (hv : T.Valid η l r) (hw : ∀ e ∈ T.bins l r, e.2-e.1 ≤ b) (hy : 0 < y) (hz : 0 < z) :
    y*z*T.fold (fun _ _ _ => 0) (treeCost f B m) l r ≤
      (y+z)*(z*T.fold (fun _ _ _ => 0) (treeCost u B m) l r +
        y*treeEnergy (fun x => g x-v x) m b l r) := by
  induction T generalizing l r with
  | leaf =>
    have hb : r-l ≤ b := hw (l,r) (by simp [Tree.bins])
    have h := mul_le_mul_of_nonneg_left (compare_bias hf hu hv.lt hb hy hz) (sq_nonneg m)
    have hn := mul_nonneg (sq_nonneg z)
      (div_nonneg (sq_nonneg (B r-B l)) (sub_nonneg.mpr hv.lt.le))
    rw [Tree.fold,Tree.fold,treeCost,treeCost,treeEnergy]
    linarith only [h,hn]
  | split t L R ih jh =>
    rw [Tree.Valid] at hv
    rw [Tree.bins] at hw
    obtain ⟨_,_,_,_,hL,hR⟩ := hv
    have left := ih hL (fun e he => hw e (Finset.mem_union_left _ he))
    have right := jh hR (fun e he => hw e (Finset.mem_union_right _ he))
    unfold treeEnergy at left right ⊢
    rw [Tree.fold,Tree.fold,zero_add,zero_add,← intervalIntegral.integral_add_adjacent_intervals
      (diff_sq hf hu l t) (diff_sq hf hu t r)]
    linarith only [left,right]

/-- Pathwise stability under a change of signal on trees with maximum width b. -/
theorem signal_change (hf : SobolevSignal f g) (hu : SobolevSignal u v) (B : ℝ → ℝ) (m : ℝ)
    (hv : T.Valid η 0 1) (hw : ∀ e ∈ T.bins 0 1, e.2-e.1 ≤ b) :
    |√(objective f B m T)-√(objective u B m T)| ≤
      √(treeEnergy (fun x => g x-v x) m b 0 1) := by
  have he : 0 ≤ treeEnergy (fun x => g x-v x) m b 0 1 := treeEnergy_nonneg zero_le_one
  apply abs_sub_le_iff.mpr
  constructor
  · refine tree_sqrt_bound (objective_nonneg f B m hv) (objective_nonneg u B m hv)
      (Real.sqrt_nonneg _) fun y z hy hz => ?_
    rw [Real.sq_sqrt he]
    exact weighted_signal hf hu B m hv hw hy hz
  · refine tree_sqrt_bound (objective_nonneg u B m hv) (objective_nonneg f B m hv)
      (Real.sqrt_nonneg _) fun y z hy hz => ?_
    rw [Real.sq_sqrt he]
    have h := weighted_signal hu hf B m hv hw hy hz
    unfold treeEnergy at h ⊢
    simp_rw [fun x => sub_sq_comm (v x) (g x)] at h
    exact h

end OracleCount.HaarRisk
