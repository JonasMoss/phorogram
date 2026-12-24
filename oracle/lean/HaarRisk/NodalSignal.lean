module

public import HaarRisk.SignalChange
public import GeneralPilot.Interpolate
import Mathlib.Tactic

/-! Piecewise affine signals and piecewise constant noise amplitudes on
one mesh. Interpolating the primitive of the noise amplitude avoids any
derivative assumption on the square root of a density at its zeros. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.HaarRisk
open GeneralPilot

/-- A nodal interpolant is a Sobolev signal for arbitrary nodal values,
whether or not it is a probability density. -/
theorem nodal_signal (f : ℝ → ℝ) (J : ℕ) :
    SobolevSignal (nodal J f) (deriv (nodal J f)) := by
  have hac (l r : ℝ) : AbsolutelyContinuousOnInterval (nodal J f) l r := hatSum_ac J _ l r
  refine ⟨hatSum_cont J _,fun l r => (hac l r).intervalIntegrable_deriv,?_,
    fun l r => (hac l r).integral_deriv_eq_sub.symm⟩
  intro l r
  obtain ⟨K,hK⟩ := hatSum_lipschitz J (fun i => f (i/J))
  refine (intervalIntegrable_const (c := (K:ℝ)^2)).mono_fun
    ((intervalIntegrable_iff.mp (hac l r).intervalIntegrable_deriv).1.pow 2)
    (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [norm_pow,norm_pow,Real.norm_of_nonneg K.coe_nonneg]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_deriv_le_of_lipschitz hK) _

variable {f c : ℝ → ℝ}

theorem nodal_signal_tendsto (hf : H1Density f) :
    Tendsto (fun J : ℕ => ∫ x in (0:ℝ)..1,
      ((Ioc (0:ℝ) 1).indicator (deriv f) x - deriv (nodal J f) x)^2) atTop (𝓝 0) := by
  refine (slope_tendsto hf.ac hf.sq).congr fun J => ?_
  rw [intervalIntegral.integral_of_le zero_le_one,intervalIntegral.integral_of_le zero_le_one]
  refine setIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
  rw [indicator_of_mem hx,sub_sq_comm]

/-- Interpolating the primitive produces step approximations in L². -/
theorem nodal_prim_tendsto (hc : Continuous c) :
    Tendsto (fun J : ℕ => ∫ x in (0:ℝ)..1,
      (c x - deriv (nodal J (prim c)) x)^2) atTop (𝓝 0) := by
  have hac : AbsolutelyContinuousOnInterval (prim c) 0 1 :=
    (hc.intervalIntegrable 0 1).absolutelyContinuousOnInterval_intervalIntegral (c:=0) (by simp)
  have hd : deriv (prim c) = c := funext fun x => (prim_deriv hc x).deriv
  have hi : IntervalIntegrable (fun x => deriv (prim c) x ^ 2) volume 0 1 := by
    rw [hd]
    exact (hc.pow 2).intervalIntegrable _ _
  have h := slope_tendsto hac hi
  simp_rw [hd,fun J x => sub_sq_comm (deriv (nodal J (prim c)) x) (c x)] at h
  exact h

theorem nodal_noise_tendsto (hf : H1Density f) :
    Tendsto (fun J : ℕ => ∫ x in (0:ℝ)..1,
      (√(ext f x) - deriv (nodal J (prim (fun y => √(ext f y)))) x)^2) atTop (𝓝 0) :=
  nodal_prim_tendsto hf.dens.cont.sqrt

end OracleCount.HaarRisk
