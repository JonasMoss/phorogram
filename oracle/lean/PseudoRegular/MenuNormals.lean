module

public import PseudoRegular.MenuCoordinate
import Mathlib.Tactic

open MeasureTheory Real Finset
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular
open SharpRisk
local notation "Ω" => ((ℕ → ℝ) × (ℕ → ℝ))
local notation "P" => (gaussLaw.prod gaussLaw)

private theorem normal_weight_deriv {n : ℕ} (w q : Fin n → ℕ) {D : ℝ} (hD : 0 < D)
    (β θ : ℝ) (ω : Ω) (i : Fin n) :
    let p := angleWeights w q D β θ
    HasDerivAt (fun x => √D * p (ω.1, Function.update ω.2 i.val x) i)
      (β*sin θ*D*(p ω i - p ω i^2)) (ω.2 i) := by
  let X := fun x => menuAngle (gridGains w q) (normalGains D) θ
    (ω.1, Function.update ω.2 i.val x)
  let v := fun j : Fin n => if j = i then sin θ * √D else 0
  have hd (j) : HasDerivAt (fun x => X x j) (v j) (ω.2 i) := by
    by_cases e : j = i
    · subst j
      simp only [X, menuAngle, gridGains, normalGains, Function.update_self, v, ite_true]
      simpa using ((((hasDerivAt_id' (ω.2 i)).const_mul (√D)).const_mul (sin θ)).const_add
        (cos θ * countGain ω.1 (w i) (q i)))
    · have hj : j.val ≠ i.val := fun h => e (Fin.ext h)
      simp only [X, menuAngle, gridGains, normalGains, Function.update_of_ne hj, v, e, ite_false]
      exact hasDerivAt_const _ _
  have h := (hasDerivAt_menuWeight β hd i).const_mul (√D)
  have hX : X (ω.2 i) = menuAngle (gridGains w q) (normalGains D) θ ω := by
    unfold X
    rw [Function.update_eq_self]
  rw [hX, Finset.sum_eq_single i] at h
  · simp only [v, ite_true] at h
    dsimp only [angleWeights]
    convert h using 1
    generalize menuWeight β _ i = y
    linear_combination (β * sin θ * (y^2-y)) * Real.sq_sqrt hD.le
  · intro j _ hji
    simp [v,hji]
  · simp

/-- The independent part of the interpolated gain, computed one standard
normal at a time by Gaussian integration by parts. -/
theorem menu_normal_ibp : MenuNormalIBP := by
  intro n w q D β θ hn hD _
  let p := angleWeights w q D β θ
  have hm (i) : Measurable fun ω => p ω i := by
    unfold p angleWeights menuWeight menuAngle gridGains normalGains countGain
    fun_prop
  have hb (i) : ∀ᵐ ω ∂P, ‖p ω i‖ ≤ 1 := by
    apply ae_of_all
    intro ω
    rw [Real.norm_eq_abs, abs_of_pos (show 0 < p ω i from menuWeight_pos _ _ _)]
    exact menuWeight_le_one _ _ _
  have hi (i) : Integrable (fun ω => p ω i) P :=
    (integrable_const (1:ℝ)).mono' (hm i).aestronglyMeasurable (hb i)
  have hh (i) : Integrable (fun ω => p ω i * normalGains D ω i) P :=
    ((menu_coordinate_integrable D i).comp_snd _).bdd_mul
      (hm i).aestronglyMeasurable (hb i)
  have hv (i) : Integrable (fun ω => p ω i - p ω i ^ 2) P := by
    simp only [sq]
    exact (hi i).sub ((hi i).bdd_mul (hm i).aestronglyMeasurable (hb i))
  have he (i : Fin n) : (∫ ω, p ω i * normalGains D ω i ∂P) =
      ∫ ω, β*sin θ*D*(p ω i - p ω i^2) ∂P := by
    have heq : (fun ω => p ω i * normalGains D ω i) =
        (fun ω => ω.2 i * (√D * p ω i)) := by
      ext ω
      unfold normalGains
      ring
    rw [heq]
    exact menu_stein_snd i (f := fun ω => √D * p ω i)
      (f' := fun ω => β*sin θ*D*(p ω i - p ω i^2))
      (fun ω => normal_weight_deriv w q hD β θ ω i) ((hi i).const_mul _)
      (heq ▸ hh i) ((hv i).const_mul _)
  change (∫ ω, ∑ i, p ω i * normalGains D ω i ∂P) = _
  rw [integral_finsetSum _ (fun i _ => hh i)]
  simp_rw [he]
  rw [← integral_finsetSum _ (fun i _ => (hv i).const_mul (β*sin θ*D)), ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  dsimp only
  rw [← mul_sum, sum_sub_distrib]
  have hs : ∑ i, p ω i = 1 := menuWeight_sum hn _ _
  rw [hs]

end OracleCount.PseudoRegular
