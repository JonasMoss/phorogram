module

public import PseudoRegular.ChainTrial
public import PseudoRegular.SubResample
public import PseudoRegular.ChainInduction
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

open ChainTrial

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}

/-- Robust chains with a strictly positive uniform probability on all
independent bridge windows whose endpoint values lie in [-1,1]. -/
theorem bridge_robust (h : IsBrownianReal W P) (k : ℕ) :
    ∃ δ L p : ℝ, 0 < δ ∧ 0 < L ∧ 0 < p ∧
      RobustBound (P.map (windowMk h 0 1)) k δ L p 0 := by
  have := (h.hasLaw_eval 0).isProbabilityMeasure
  let μ := P.map (windowMk h 0 1)
  have hμ : IsProbabilityMeasure μ := by unfold μ; infer_instance
  have hν : IsProbabilityMeasure (μ.map unitBridge) := by infer_instance
  obtain ⟨q,hq,hM⟩ := bridge_fin_disjoint h k
  let p := min q 1 / 2
  have hp : 0 < p := by unfold p; positivity
  have hp' : p ≤ 1/2 := by unfold p; gcongr; exact min_le_right _ _
  obtain ⟨M,hm,hE,hn⟩ := shiftNet_scale k hp (by linarith) hM
  let r := √(childLen M)
  let δ := r / 2
  let L := δ*r/2
  have hr : 0 < r := sqrt_pos.mpr (childLen_pos hm)
  have hr' : r < 1 := by
    unfold r
    nlinarith [Real.sq_sqrt (childLen_pos hm).le,childLen_small hm]
  have hδ : 0 < δ := half_pos hr
  have hl : 0 < L := half_pos (mul_pos hδ hr)
  refine ⟨δ,L,p,hδ,hl,hp,robust_induction (μ := μ) (by unfold δ; linarith) hp' hr hr' ?_⟩
  intro ε _ ih a b ha hb
  obtain ⟨E,he,heq,hgood⟩ := hE a b ha hb
  let B := success a b M δ L ε
  have hb' : MeasurableSet B := success_meas a b
  let D := {x : ChainPaths k × Noise k M | (frame M x.1,x.2) ∈ B}
  have hd : MeasurableSet D := by
    have hf : Measurable (frame (k := k) M) :=
      Measurable.of_eval fun i => (endpointData_meas _ _).comp (measurable_pi_apply i)
    exact ((hf.comp measurable_fst).prodMk measurable_snd) hb'
  have hlow : p ≤ (Measure.pi fun _ : ChainRow k => μ).real E * (1/2) := by
    have hh : q ≤ (Measure.pi fun _ : ChainRow k => μ).real E := heq
    unfold p
    linarith [min_le_left q (1:ℝ)]
  refine hlow.trans (le_trans (trial_amplify_prod (N := ↥(shiftNet k M δ))
    (μ.map unitBridge) he hd (p := p) (by norm_num) ?_) ?_)
  · intro x hx
    obtain ⟨S,hs,hin,hsize⟩ := hgood x hx
    refine ⟨S,hin,?_,fun w t => childPaths a b w.val t.val (frame M x) ⁻¹'
      chainRobust k δ L ε,?_,?_,?_⟩
    · rw [Fintype.card_coe]
      linarith [hn δ S.card hsize]
    · intro w t
      exact chainRobust_closed.measurableSet.preimage
        ((childPaths_cont a b w.val t.val).comp
          (continuous_const.prodMk continuous_id)).measurable
    · intro w t
      exact active_prob a b ih.pinned hm hδ le_rfl w.property (hs t.val t.property).2
    · intro y hy w hw
      obtain ⟨t,ht⟩ := hy ⟨w,hw⟩
      exact ⟨t.val,(hs t.val t.property).1,ht⟩
  · refine le_trans (subBridge_resample (ChainRow k) h (leftTime M) (rightTime M)
      (childLen_pos hm) (rightTime_eq hm) (child_disjoint hm) hb').le ?_
    exact measureReal_mono fun x hx => success_lift a b hm hδ hl.le le_rfl hx

end OracleCount.PseudoRegular
