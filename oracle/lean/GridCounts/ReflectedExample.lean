module
public import GridCounts.ReflectedPilot
public import GridCounts.MixDensity
public import KernelSlope.UniformRate
public import KernelSlope.UniformGlobal
import Mathlib.Tactic

/-! # The reflected pilot for a density with a nonzero right slope

For oracle/notes/ratio-one-general.md, §§1–3, Corollary 3. On
2/3 + x² the sample comparison applies at bandwidth n^(-1/5)
even though the slope at 1 has error two for every sample.
-/

open MeasureTheory Set Real Filter
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open scoped Topology
open KernelSlope

theorem quadratic_reflected_slopes :
    PilotSlopes quadraticDensity (fun n X => kernelPilot (fifthBandwidth n) X) :=
  reflected_pilot_slopes quadratic_smooth (fun x hx => (quadratic_positive x hx).le)
    fifth_bandwidth.1 fifth_bandwidth.2

theorem quadratic_reflected_not_global :
    ¬ (∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => (iidLaw (densLaw quadraticDensity) n).real
      {X | ∃ x ∈ Icc (0:ℝ) 1, ε < |deriv (kernelPilot (fifthBandwidth n) X) x -
        derivWithin quadraticDensity (Icc 0 1) x|}) atTop (𝓝 0)) := by
  intro h
  have he := ((kernel_global_iff quadratic_smooth (fun x hx => (quadratic_positive x hx).le)
    fifth_bandwidth.1 fifth_bandwidth.2).mp h).2
  have hd : DifferentiableAt ℝ quadraticDensity 1 := by unfold quadraticDensity; fun_prop
  rw [hd.derivWithin (uniqueDiffOn_Icc zero_lt_one 1 (right_mem_Icc.mpr zero_le_one)),
    quadratic_deriv] at he
  norm_num at he

theorem quadratic_reflected_windows :
    ∃ F : ℝ, 0 ≤ F ∧ ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 →
      ∃ (N : ℕ) (K : ℝ), 0 < N ∧ 0 ≤ K ∧ ∀ {ζ R η : ℝ}, 0 < ζ → 0 < R → 0 < η →
        ∀ᶠ n in atTop, ∃ d : ℝ, 2*R/cubeTime n ≤ d ∧ d ≤ 2*R/cubeTime n+1/visitGrid n ∧
          ∃ k m p, ∃ v : GuardedCover n k m p (cubeTime n) (visitGrid n) 0 δ ζ R
            quadraticDensity, v.Tiled N d ∧
            v.PilotComparison (G := ⌊cubeTime n ^ 2⌋₊) (kernelPilot (fifthBandwidth n)) η
              ((K/R + K*ζ + F*δ^((8:ℝ)/15)) * (cubeTime n*(visitGrid n/cubeTime n)^((1:ℝ)/5))) :=
  reflected_pilot_windows (G := fun n => ⌊cubeTime n ^ 2⌋₊)
    quadratic_smooth quadratic_positive integer_sample_regime integer_sample_small
    fifth_bandwidth.1 fifth_bandwidth.2

theorem quadratic_slope_lipschitz :
    LipschitzOnWith 2 (derivWithin quadraticDensity (Icc 0 1)) (Icc 0 1) := by
  have hd (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : derivWithin quadraticDensity (Icc 0 1) x = 2*x := by
    have h : DifferentiableAt ℝ quadraticDensity x := by unfold quadraticDensity; fun_prop
    exact (h.derivWithin (uniqueDiffOn_Icc zero_lt_one x hx)).trans (quadratic_deriv x)
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  rw [hd x hx,hd y hy,Real.dist_eq,Real.dist_eq,← mul_sub,abs_mul]
  norm_num

/-- The scaled slope condition holds even on the integer grid of size floor(n^(2/3)). -/
theorem quadratic_reflected_scaled {s ε : ℝ} (hs : 0 < s) (he : 0 < ε) :
    Tendsto (fun n : ℕ => (iidLaw (densLaw quadraticDensity) n).real {X | ∃ x ∈ Icc s (1-s),
      ε < √(visitGrid n/cubeTime n) *
        |deriv (kernelPilot (fifthBandwidth n) X) x - deriv quadraticDensity x|}) atTop (𝓝 0) := by
  refine kernel_fifth_scaled (l := fun n => visitGrid n/cubeTime n) quadratic_smooth
    (fun x hx => (quadratic_positive x hx).le) quadratic_slope_lipschitz ?_ ?_ hs he
  · exact .of_forall fun n => by unfold visitGrid cubeTime; positivity
  refine squeeze_zero' ?_ ?_ (fifth_rate_power (by norm_num : (1:ℝ)/3 < 2/5)).2
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hlog := log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast hn)
    unfold visitGrid cubeTime
    positivity
  filter_upwards [eventually_ge_atTop 1,integer_sample_regime.root] with n hn ht
  have hlog := log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast hn)
  have hgrid : visitGrid n/cubeTime n ≤ cubeTime n :=
    (div_le_iff₀ ht).mpr ((Nat.floor_le (sq_nonneg (cubeTime n))).trans_eq (sq _))
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hgrid hlog) (by positivity)

end OracleCount.GridCone
