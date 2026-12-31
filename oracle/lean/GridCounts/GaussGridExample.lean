module
public import GridCounts.GaussGrid
public import GridCounts.PathExample
public import GridCounts.PowerGrid
import Mathlib.Tactic

/-! # Gaussian grid windows for the quadratic density

For oracle/notes/ratio-one-general.md, §5, Step 2, (5.2). At 1/2 the
slope is one. Round the number of cells in each half of the window
down to an integer and take the Gaussian marginal of the coupling in §4.
-/

open Real Set MeasureTheory Filter
open scoped ContDiff
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open KernelSlope

theorem quadratic_gauss_grid {d : ℝ} (hd : 1/3 < d) (hu : d ≤ 2/3) :
    1 ≤ |deriv quadraticDensity (1/2)| ∧
    ∃ χ, LocalCutoff (1/4) (1/2) χ ∧ ContDiff ℝ ∞ χ ∧
      ∀ᶠ n in atTop,
        let G := floorPowerGrid d n
        let m := ⌊G/cubeTime n⌋₊
        let w := (m:ℝ)/G
        let l := 1/2-w
        let r := 1/2+w
        0 < m ∧ 0 < w ∧ w ≤ 1/4 ∧
          ∃ t : Fin (2*m+1) → Icc l r, WindowGrid (cubeTime n) (G/cubeTime n) (1/2) 1 t ∧
            ∃ P : Measure (WindowPath l r), IsProbabilityMeasure P ∧
              WindowGaussian quadraticDensity l r (cubeTime n) P := by
  obtain ⟨χ,hχ,hχ'⟩ := smooth_local_cutoff (by norm_num : (0:ℝ) < 1/4) (1/2)
  refine ⟨by norm_num [quadratic_deriv],χ,hχ,hχ',?_⟩
  have hf := smooth_h1_density quadratic_smooth (fun x hx => (quadratic_positive x hx).le)
  obtain ⟨C,_,h⟩ := poisson_path_uniform hf
  have hg := power_sample_regime hd hu
  have ht : Tendsto cubeTime atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).comp tendsto_natCast_atTop_atTop
  filter_upwards [hg.root,hg.size,hg.fine.eventually_ge_atTop 1,ht.eventually_ge_atTop 4,
    h 1 1 one_pos] with n hT hG hL h4 hn
  intro G m w l r
  have hG' : 0 < G := hG
  have hm : 0 < m := Nat.floor_pos.mpr hL
  have hw : w ≤ 1/cubeTime n := by
    refine (div_le_div_of_nonneg_right
      (Nat.floor_le (by positivity : 0 ≤ G/cubeTime n)) hG'.le).trans_eq ?_
    field_simp
  have hp : 0 < w := by unfold w; positivity
  have hw' : w ≤ 1/4 := hw.trans (one_div_le_one_div_of_le (by norm_num) h4)
  have hl : 0 ≤ l := by unfold l; linarith only [hw']
  have hr : r ≤ 1 := by unfold r; linarith only [hw']
  have hlen : r-l = ((2*m : ℕ):ℝ)/G := by
    unfold r l w
    push_cast
    ring
  let t : Fin (2*m+1) → Icc l r := fun i => ⟨l+i.val/G,by
    have hi : i.val ≤ 2*m := Nat.lt_succ_iff.mp i.isLt
    exact ⟨le_add_of_nonneg_right (by positivity),by
      rw [← le_sub_iff_add_le',hlen]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hi) hG'.le⟩⟩
  obtain ⟨J,hJ,hj⟩ := hn hl (by unfold l r; linarith only [hp]) hr
    (by rw [mul_div_assoc]; unfold l r; linarith only [hw])
  refine ⟨hm,hp,hw',t,⟨hT,by positivity,hl,hr,sub_le_sub_left hw _,add_le_add_right hw _,
    ?_,?_,?_⟩,J.snd,inferInstance,hj.gaussian⟩
  · simp [t]
  · simp only [t,Fin.val_last,← hlen,add_sub_cancel]
  · intro i
    simp only [t,Fin.val_succ,Fin.val_castSucc,Nat.cast_add,Nat.cast_one]
    field_simp
    ring

end OracleCount.GridCone
