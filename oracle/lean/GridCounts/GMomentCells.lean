module
public import GridCounts.GaussError
public import GridCounts.VisitGaps
public import KernelSlope.UniformDensity
import Mathlib.Tactic

/-! # Cell parameters at the true slope

For oracle/notes/ratio-one-general.md §5, Step 2, (5.3). When the
target has the true slope, the residual drift comes only from the
curvature of the density. Both relative variance error and standardized
drift are bounded by C/T throughout the window.
-/

open MeasureTheory ProbabilityTheory Set Real Filter
open scoped NNReal Topology
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open KernelSlope

theorem moment_cells {f : ℝ → ℝ} [IsProbabilityMeasure (densLaw f)] {L : ℝ≥0} {R : ℝ}
    (hf : ContDiffOn ℝ 1 f (Icc 0 1)) (hp : ∀ u ∈ Icc (0:ℝ) 1, 0 < f u)
    (hl : LipschitzOnWith L (derivWithin f (Icc 0 1)) (Icc 0 1)) (hR : 0 ≤ R) :
    ∃ C > (0:ℝ), ∀ {k : ℕ} {l r T Λ x : ℝ} {t : Fin (k+1) → Icc l r},
      WindowGrid T Λ x R t → 1 ≤ Λ → x ∈ Ioo (0:ℝ) 1 →
      let v := gridVariance f T t
      let w := refVariance k f x Λ
      let m := gridDrift f T x (deriv f x) t
      (∀ i, 0 < v i) ∧ (∀ i, 0 < w i) ∧ (∀ i, |((v i:ℝ)-w i)/w i| ≤ C/T) ∧
      (∀ i, (m i)^2/(w i:ℝ) ≤ (C/T)^2) := by
  have hf' := smooth_h1_density hf (fun u hu => (hp u hu).le)
  obtain ⟨a,ha,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr zero_le_one)
    hf.continuousOn
  have hlow : ∀ y ∈ Icc (0:ℝ) 1, f a ≤ f y := fun _ hy => hmin hy
  have hm := hp a ha
  obtain ⟨D,hD⟩ := visit_density_slope hf
  have hd := hD.nonneg
  let A := D*R/f a
  let B := √(R^2/f a)*L*R
  have hA : 0 ≤ A := by unfold A; positivity
  have hB : 0 ≤ B := by unfold B; positivity
  refine ⟨1+A+B,by positivity,?_⟩
  intro k l r T Λ x t ht hΛ hx
  have hT := ht.time
  have hw := div_pos (hp x (Ioo_subset_Icc_self hx)) ht.mesh
  have hc (i : Fin k) := gauss_cell_bound hf' hm hlow hD hl hx hT hR
    (ht.left.trans (t i.castSucc).property.1)
    (show (t i.castSucc).val < (t i.succ).val from ht.increasing Fin.castSucc_lt_succ)
    ((t i.succ).property.2.trans ht.right)
    (ht.lower.trans (t i.castSucc).property.1) ((t i.succ).property.2.trans ht.upper) (deriv f x)
  refine ⟨fun i => Real.toNNReal_pos.mpr (hc i).1,fun _ => Real.toNNReal_pos.mpr hw,?_,?_⟩
  · intro i
    obtain ⟨hpos,hvar,_⟩ := hc i
    rw [ht.step i,show 1/Λ*f x = f x/Λ by ring,← div_div] at hvar
    dsimp only [gridVariance,refVariance]
    rw [Real.coe_toNNReal _ hpos.le,Real.coe_toNNReal _ hw.le]
    exact hvar.trans (div_le_div_of_nonneg_right (show A ≤ 1+A+B by linarith) hT.le)
  · intro i
    have hshift := (hc i).2.2
    rw [ht.step i,show 1/Λ*f x = f x/Λ by ring,sub_self,abs_zero,zero_add] at hshift
    dsimp only [gridDrift,refVariance]
    rw [Real.coe_toNNReal _ hw.le]
    refine hshift.trans ?_
    calc
      _ ≤ R^2/f a * (L*(R/T))^2 :=
        mul_le_of_le_one_left (by positivity) (one_div_le_one_div_of_le zero_lt_one hΛ
          |>.trans (by norm_num))
      _ = (B/T)^2 := by
        unfold B
        rw [div_pow,mul_pow,mul_pow,mul_pow,Real.sq_sqrt (by positivity)]
        ring
      _ ≤ _ := pow_le_pow_left₀ (by positivity)
        (div_le_div_of_nonneg_right (show B ≤ 1+A+B by linarith) hT.le) _

end OracleCount.GridCone
