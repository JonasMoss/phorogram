module
public import GridCounts.StableGaussian
import Mathlib.Tactic

/-! # Disjoint translates of a selected event

For oracle/notes/ratio-one-general.md §8, hypothesis (J).
If each of n consecutive shifts leaves the selected event, then
its n translates are pairwise disjoint. Compare their Gaussian masses
using only the two coordinates affected by the shifts.
-/

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {k n : ℕ} {u D H d : ℝ} {i j : Fin k} {E F : Set (Fin k → ℝ)}

theorem stableShift_add (i j : Fin k) (z w : ℝ) :
    stableShift i j (z+w) = stableShift i j z + stableShift i j w := by
  ext t
  simp only [stableShift,Pi.add_apply]
  split_ifs <;> ring

theorem stable_pack_disjoint
    (h : ∀ v ∈ E, ∀ a : ℕ, 0 < a → a ≤ n → v + stableShift i j (a*d) ∉ E) :
    Pairwise (fun a b : Fin n => Disjoint
      {v | v - stableShift i j ((a.val+1:ℕ)*d) ∈ E}
      {v | v - stableShift i j ((b.val+1:ℕ)*d) ∈ E}) := by
  have ha (a b : Fin n) (hab : a < b) :
      Disjoint {v | v - stableShift i j ((a.val+1:ℕ)*d) ∈ E}
        {v | v - stableShift i j ((b.val+1:ℕ)*d) ∈ E} := by
    refine Set.disjoint_left.mpr ?_
    intro v hx hy
    let l := b.val-a.val
    have hl : 0 < l := Nat.sub_pos_of_lt hab
    have hn : l ≤ n := (Nat.sub_le _ _).trans b.isLt.le
    have he : ((b.val+1:ℕ):ℝ)*d = ((a.val+1:ℕ):ℝ)*d + (l:ℝ)*d := by
      rw [← add_mul,← Nat.cast_add]
      exact congrArg (fun t : ℕ => (t:ℝ)*d) (by unfold l; omega)
    apply h _ hy l hl hn
    rw [he,stableShift_add,← sub_sub,sub_add_cancel]
    exact hx
  intro a b hab
  rcases lt_or_gt_of_ne hab with hlt|hgt
  · exact ha _ _ hlt
  exact (ha _ _ hgt).symm

theorem stable_pack_mass (hu : 0 < u) (hD : 0 < D) (hij : i ≠ j)
    (he : MeasurableSet E) (hbound : ∀ v ∈ E, |v i| ≤ H ∧ |v j| ≤ H)
    (hd : |d| ≤ D) (hsmall : 10*D*H + 20*D^2 ≤ u) :
    (normalProduct 0 (fun _ : Fin k => u.toNNReal)).real E ≤
      exp 1 * (normalProduct 0 (fun _ : Fin k => u.toNNReal)).real
        {v | v - stableShift i j d ∈ E} := by
  let μ := normalProduct 0 (fun _ : Fin k => u.toNNReal)
  let g := normalDensity 0 (fun _ : Fin k => u.toNNReal)
  let A := {v | v - stableShift i j d ∈ E}
  have hm : MeasurableSet A := he.preimage (measurable_id.sub_const _)
  have hv : ∀ _ : Fin k, 0 < u.toNNReal := fun _ => Real.toNNReal_pos.mpr hu
  have htr : μ A = ∫⁻ v in E, ENNReal.ofReal (g (v + stableShift i j d)) := by
    unfold μ
    rw [normalProduct_eq_withDensity 0 hv,withDensity_apply _ hm,
      ← lintegral_indicator hm,← lintegral_add_right_eq_self _ (stableShift i j d),
      ← lintegral_indicator he]
    refine lintegral_congr fun v => ?_
    simp only [Set.indicator,A,mem_ofPred_eq,add_sub_cancel_right,g]
  have hj : μ E ≤ ENNReal.ofReal (exp 1)*μ A := by
    rw [htr,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    unfold μ
    rw [normalProduct_eq_withDensity 0 hv,withDensity_apply _ he]
    refine setLIntegral_mono' he ?_
    intro v hv
    have hzero : stableShift i j 0 = 0 := by ext; simp [stableShift]
    obtain ⟨hi',hj'⟩ := hbound v hv
    have h := stable_density hu hij hsmall v 0 d (by simpa [hzero]) (by simpa [hzero])
      (by rw [sub_zero]; linarith)
    rw [hzero,add_zero] at h
    rw [← ENNReal.ofReal_mul (exp_pos 1).le]
    exact ENNReal.ofReal_le_ofReal h
  have hreal := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) hj
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (exp_pos _).le] at hreal
  exact hreal

end OracleCount.GridCone
