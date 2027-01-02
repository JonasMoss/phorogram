module
public import GridCounts.TieOracle
public import GridCounts.GaussExample
import Mathlib.Tactic

/-! # A nonempty window for both Step 3a estimates

For oracle/notes/ratio-one-general.md, §5, Theorem 1.
Use f(x) = 2/3 + x² at x = 1/2, the grid floor(n^(5/12)),
and the reflected pilot with bandwidth n^(-1/5).
-/

open MeasureTheory Real Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open KernelSlope

theorem quadratic_gap {d : ℝ} (hd : 1/3 < d) (hu : d < 22/51) :
    FixedGap quadraticDensity (fun _ => quadraticDensity) (floorPowerGrid d) (1/4) 1 ∧
    ReflectedGap quadraticDensity fifthBandwidth (floorPowerGrid d) (1/4) 1 := by
  have hg := power_sample_regime hd (by linarith)
  have hG := Eventually.of_forall (fun n => (floorPowerGrid_le d n).2) (f := atTop)
  have hz : (0:ℝ) < 1/4 := by norm_num
  have hlog := (tie_fifth_rates quadratic_smooth (fun _ h => (quadratic_positive _ h).le)
    quadratic_slope_lipschitz fifth_range hg hu hG hz one_pos).1
  exact ⟨oracle_gap quadratic_smooth quadratic_positive quadratic_slope_lipschitz
    hg.fine hlog hz one_pos, fifth_gap quadratic_smooth quadratic_positive
    quadratic_slope_lipschitz fifth_range hg hu hG hz one_pos⟩

theorem quadratic_window_gap :
    ∃ χ, LocalCutoff (1/4) (1/2) χ ∧ ∀ ε > (0:ℝ), ∀ᶠ n in atTop,
      let G := floorPowerGrid (5/12) n
      let m := ⌊G/cubeTime n⌋₊
      let l := 1/2-(m:ℝ)/G
      let r := 1/2+(m:ℝ)/G
      0 < m ∧ ∃ (J : Measure (LocalPoints × WindowPath l r)) (_ : IsProbabilityMeasure J),
        WindowGapBound quadraticDensity n G l r (1/2) ε
          (fun _ => quadraticDensity) (fun _ => 1) J ∧
        WindowGapBound quadraticDensity n G l r (1/2) ε
          (kernelPilot (fifthBandwidth n)) (cutSlope χ (fifthBandwidth n) (1/2)) J := by
  have hd : (1:ℝ)/3 < 5/12 := by norm_num
  obtain ⟨ha,hb⟩ := quadratic_gap hd (by norm_num)
  obtain ⟨_,_,_,_,h⟩ := shared_gap ha hb
  obtain ⟨_,χ,hχ,_,ht⟩ := quadratic_gauss_grid hd (by norm_num)
  refine ⟨χ,hχ,fun ε he => ?_⟩
  filter_upwards [ht,h ε he] with n hn hu
  intro G m l r
  obtain ⟨hm,_,hw,t,hgrid,_⟩ := hn
  have hl : 1/4 ≤ l := by unfold l; linarith only [hw]
  have hr : r ≤ 1-1/4 := by unfold r; linarith only [hw]
  obtain ⟨J,hJ,_,ha',hb'⟩ := hu (by norm_num) hl hr hgrid (by positivity)
  norm_num [quadratic_deriv] at ha'
  exact ⟨hm,J,hJ,ha',hb' χ hχ⟩

end OracleCount.GridCone
