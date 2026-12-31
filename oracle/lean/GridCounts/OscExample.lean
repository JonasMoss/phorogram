module
public import GridCounts.PowerGrid
public import GridCounts.ReflectedExample
public import KernelSlope.OscRates
import Mathlib.Tactic

/-! # The reflected pilot on two integer grids

For oracle/notes/ratio-one-general.md, §§1–3, Theorems 1 and 2.
Use the quadratic density 2/3 + x² and the bandwidth n^(-1/5).
Both grids also satisfy the hypotheses of sample Corollary 3.
-/

open MeasureTheory Set Real Filter
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open KernelSlope

theorem quadratic_oscillation {s R : ℝ} (hs : 0 < s) (hR : 0 < R) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop,
      ∃ bad : Set (Fin n → ℝ), MeasurableSet bad ∧
        (iidLaw (densLaw quadraticDensity) n).real bad ≤ 4/(n:ℝ) ∧
        ∀ X ∉ bad, ∀ x ∈ Icc s (1-s), ∀ y ∈ Icc s (1-s), cubeTime n*|x-y| ≤ 2*R →
          |deriv (kernelPilot (fifthBandwidth n) X) x - deriv (kernelPilot (fifthBandwidth n) X) y|
            ≤ K * √(log (n:ℝ))/cubeTime n := by
  obtain ⟨K,hK,hw⟩ := fifth_range.oscillation quadratic_smooth
    (fun x hx => (quadratic_positive x hx).le) quadratic_slope_lipschitz hs hR
  refine ⟨K,hK,?_⟩
  filter_upwards [hw,integer_sample_regime.root] with n hn ht
  obtain ⟨bad,hm,hp,he⟩ := hn
  exact ⟨bad,hm,hp,fun X hx => he X hx ht⟩

theorem quadratic_rates_one :
    ReflectedRates quadraticDensity fifthBandwidth (floorPowerGrid (5/12)) (17/5) (17/5) :=
  reflected_rates_one quadratic_smooth (fun x hx => (quadratic_positive x hx).le)
    quadratic_slope_lipschitz fifth_range (by norm_num : (5:ℝ)/12 < 22/51)
    (.of_forall (floorPowerGrid_le _))

theorem quadratic_rates_two :
    ReflectedRates quadraticDensity fifthBandwidth (floorPowerGrid (3/5)) (11/10) 1 :=
  reflected_rates_two quadratic_smooth (fun x hx => (quadratic_positive x hx).le)
    quadratic_slope_lipschitz fifth_range (by norm_num : (3:ℝ)/5 < 7/11)
    (.of_forall (floorPowerGrid_le _))

theorem quadratic_power_windows {a : ℝ} (ha : 1/3 < a) (ha' : a ≤ 2/3) :
    ∃ F : ℝ, 0 ≤ F ∧ ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 →
      ∃ (N : ℕ) (K : ℝ), 0 < N ∧ 0 ≤ K ∧ ∀ {ζ R η : ℝ}, 0 < ζ → 0 < R → 0 < η →
        ∀ᶠ n in atTop, ∃ d : ℝ, 2*R/cubeTime n ≤ d ∧ d ≤ 2*R/cubeTime n+1/floorPowerGrid a n ∧
          ∃ k m p, ∃ v : GuardedCover n k m p (cubeTime n) (floorPowerGrid a n) 0 δ ζ R
            quadraticDensity, v.Tiled N d ∧
            v.PilotComparison (G := ⌊(n:ℝ)^a⌋₊) (kernelPilot (fifthBandwidth n)) η
              ((K/R + K*ζ + F*δ^((8:ℝ)/15)) * (cubeTime n*(floorPowerGrid a n/cubeTime n)^((1:ℝ)/5))) :=
  reflected_pilot_windows (G := fun n => ⌊(n:ℝ)^a⌋₊)
    quadratic_smooth quadratic_positive (power_sample_regime ha ha') (power_sample_small ha ha')
    fifth_bandwidth.1 fifth_bandwidth.2

end OracleCount.GridCone
