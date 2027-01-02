module
public import GridCounts.GMomentBridgeClock
import Mathlib.Tactic

/-! # Uniform approximation modulo an affine function

For oracle/notes/ratio-one-general.md §5, Step 2, (5.3).
The unconditioned Brownian window shares the KMT probability space.
Removing the tangent correction keeps the whole empirical comparison
on that space without an exceptional event due to changing marginals.
-/

open MeasureTheory ProbabilityTheory Set Real Filter
open scoped NNReal Topology
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open GeneralPilot

variable {f : ℝ → ℝ} {l r D R T C : ℝ} {n : ℕ}

private theorem moment_bridge_identity (ht : 0 < T) (hc : T^3 = (n:ℝ))
    (X : Fin n → ℝ) (W : ℝ≥0 → ℝ) (t : ℝ)
    (Z : WindowPath l r) (hw : t ∈ Icc l r)
    (hz : Z ⟨t,hw⟩ = √T*(W (probClock f t).toNNReal - W (probClock f l).toNNReal)) :
    T^2*leftCDF X t - T^2*(stepGaussian f T Z t + (-√T*W 1*f l/T^2)*t) -
      (√T*W (probClock f l).toNNReal - √T*W 1*(probClock f l - l*f l)) =
    bridgeError f X W t / T - √T*W 1*(probClock f t - probClock f l - (t-l)*f l) := by
  rw [stepGaussian,dite_eq_left hw,hz,bridgeError,bridge_scale_eq ht hc,← hc]
  unfold Penalised.bridgeAt probClock
  field_simp
  ring

theorem moment_bridge_mass (hf : H1Density f) (hd : BoundedSlope 0 1 D f)
    (hl : 0 ≤ l) (hr : r ≤ 1) (ht : 1 ≤ T) (hc : T^3 = (n:ℝ))
    (hw : T*(r-l) ≤ 2*R) (X : Fin n → ℝ) (W : ℝ≥0 → ℝ)
    (Z : WindowPath l r) (hz : ∀ t : Icc l r,
      Z t = √T*(W (probClock f t.val).toNNReal - W (probClock f l).toNNReal))
    (h1 : |W 1| ≤ 2*log (n:ℝ))
    (hk : ∀ t ∈ Icc (0:ℝ) 1, |bridgeError f X W t| ≤ C*log (n:ℝ)) :
    ∃ c : ℝ, MassClose 0 (T*(r-l)) ((C+8*D*R^2)*(log (n:ℝ)/T))
      (stepMass T l (leftCDF X))
      (stepMass T l (fun u => stepGaussian f T Z u + c*u)) := by
  have ht' := zero_lt_one.trans_le ht
  refine ⟨-√T*W 1*f l/T^2,MassClose.symm
    ⟨√T*W (probClock f l).toNNReal - √T*W 1*(probClock f l - l*f l),?_⟩⟩
  intro z h
  have hz' : l+z/T ∈ Icc l r :=
    ⟨le_add_of_nonneg_right (div_nonneg h.1 ht'.le),
      by linarith only [(div_le_iff₀ ht').mpr (show z ≤ (r-l)*T by rw [mul_comm]; exact h.2)]⟩
  have hlen := (mul_le_mul_of_nonneg_left (sub_le_sub_right hz'.2 l) ht'.le).trans hw
  have he := moment_clock_scaled hf hd hl hz'.1 (hz'.2.trans hr) ht hlen
    (Real.log_natCast_nonneg n) h1
  rw [stepMass,stepMass,moment_bridge_identity ht' hc X W _ Z hz' (hz ⟨_,hz'⟩),add_mul]
  refine (abs_sub _ _).trans (add_le_add ?_ he)
  rw [abs_div,abs_of_pos ht',← mul_div_assoc]
  exact div_le_div_of_nonneg_right (hk _ (Icc_subset_Icc hl hr hz')) ht'.le

end OracleCount.GridCone
