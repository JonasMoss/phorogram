module
public import GridCounts.GaussProduct
import Mathlib.Tactic

/-! # Comparing an exterior shell with the interior interval

For oracle/notes/ratio-one-general.md §8, hypothesis (J).
The density ratio need only hold on the selected shell. This compares
their probabilities even if the radius vanishes.
-/

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {η c r : ℝ} {E F : Set ℝ}

private theorem shell_volume (hr : 0 ≤ r) (hη : 0 ≤ η)
    (he : ∀ z ∈ E, r ≤ |z-c| ∧ |z-c| ≤ (1+η)*r) :
    volume E ≤ ENNReal.ofReal η * volume (Ioo (c-r) (c+r)) := by
  have hs : E ⊆ Icc (c-(1+η)*r) (c-r) ∪ Icc (c+r) (c+(1+η)*r) := by
    intro z hz
    obtain ⟨hl,hb⟩ := he z hz
    obtain ⟨ha,hd⟩ := abs_le.mp hb
    rcases le_abs.mp hl with hp|hn
    · exact Or.inr ⟨by linarith,by linarith⟩
    · exact Or.inl ⟨by linarith,by linarith⟩
  refine ((measure_mono hs).trans (measure_union_le _ _)).trans_eq ?_
  rw [Real.volume_Icc,Real.volume_Icc,Real.volume_Ioo,← ENNReal.ofReal_add
      (by nlinarith : 0 ≤ c-r-(c-(1+η)*r)) (by nlinarith),← ENNReal.ofReal_mul hη]
  congr 1
  ring

theorem stable_weighted_shell (hr : 0 ≤ r) (hη : 0 ≤ η)
    (hEme : MeasurableSet E) (g : ℝ → ℝ) (hg : ∀ z, 0 ≤ g z)
    (he : ∀ z ∈ E, r ≤ |z-c| ∧ |z-c| ≤ (1+η)*r)
    (hf : ∀ z, |z-c| < r → z ∈ F)
    (hcomp : ∀ z ∈ E, ∀ w, |w-c| ≤ r → g z ≤ exp 1 * g w) :
    (∫⁻ z in E, ENNReal.ofReal (g z)) ≤ ENNReal.ofReal (exp 1*η) *
      ∫⁻ z in F, ENNReal.ofReal (g z) := by
  let S := g '' Icc (c-r) (c+r)
  let a := sInf S
  have hc : c ∈ Icc (c-r) (c+r) := ⟨by linarith,by linarith⟩
  have ha : 0 ≤ a := le_csInf ⟨_,c,hc,rfl⟩ (by rintro _ ⟨z,_,rfl⟩; exact hg z)
  have hb : BddBelow S := ⟨0,by rintro _ ⟨z,_,rfl⟩; exact hg z⟩
  have hE (z) (hz : z ∈ E) : g z ≤ exp 1*a := by
    rw [mul_comm,← div_le_iff₀ (exp_pos 1)]
    refine le_csInf ⟨_,c,hc,rfl⟩ ?_
    rintro _ ⟨w,hw,rfl⟩
    rw [div_le_iff₀ (exp_pos 1),mul_comm]
    exact hcomp z hz w (abs_le.mpr ⟨by linarith [hw.1],by linarith [hw.2]⟩)
  have hF : Ioo (c-r) (c+r) ⊆ F :=
    fun w hw => hf w (abs_lt.mpr ⟨by linarith [hw.1],by linarith [hw.2]⟩)
  have hl : (∫⁻ z in Ioo (c-r) (c+r), ENNReal.ofReal a) ≤ ∫⁻ z in F, ENNReal.ofReal (g z) := by
    refine le_trans ?_ (lintegral_mono_set hF)
    exact setLIntegral_mono' measurableSet_Ioo fun z hz =>
      ENNReal.ofReal_le_ofReal (csInf_le hb ⟨z,Ioo_subset_Icc_self hz,rfl⟩)
  have hu : (∫⁻ z in E, ENNReal.ofReal (g z)) ≤ ∫⁻ _z in E, ENNReal.ofReal (exp 1*a) := by
    exact setLIntegral_mono' hEme fun z hz => ENNReal.ofReal_le_ofReal (hE z hz)
  refine hu.trans (le_trans ?_ (mul_le_mul_right hl _))
  rw [setLIntegral_const,setLIntegral_const,ENNReal.ofReal_mul (exp_pos 1).le,
    ENNReal.ofReal_mul (exp_pos 1).le]
  exact (mul_le_mul_right (shell_volume hr hη he) _).trans_eq (by ring)

end OracleCount.GridCone
