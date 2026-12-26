module
public import Penalised.GluePatch
public import Penalised.Estimator
import Mathlib.Tactic

/-! Measurability of the squared error on a fixed subinterval. -/
open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Local

theorem patch_measurable {n : ℕ} {fit : (Fin n → ℝ) → Bins}
    (h : Coded fit) {f : ℝ → ℝ} (hf : H1Density f) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    Measurable fun X => ∫ t in a..b, (f t - histogram X (fit X) t)^2 := by
  refine h.measurable (fun X B => ∫ t in a..b, (f t - histogram X B t)^2) ?_
  intro B
  let g := fun t : ℝ => f (max 0 (min t 1))
  have hg : Continuous g := by
    apply hf.ac.continuousOn.comp_continuous (f := fun t : ℝ => max 0 (min t 1))
    · fun_prop
    · intro t
      rw [uIcc_of_le zero_le_one]
      exact ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
  have hm : Measurable fun z : (Fin n → ℝ) × ℝ => histogram z.1 B z.2 := by
    unfold histogram
    refine Finset.measurable_sum _ fun e _ => ?_
    have hh : Measurable fun z : (Fin n → ℝ) × ℝ => sampleHeight z.1 e.1 e.2 :=
      ((measurable_sampleMass n e.1 e.2).div_const _).comp measurable_fst
    exact hh.indicator (measurable_snd (measurableSet_Ico (a := e.1) (b := e.2)))
  have hi : Measurable fun z : (Fin n → ℝ) × ℝ => (g z.2 - histogram z.1 B z.2)^2 :=
    ((hg.measurable.comp measurable_snd).sub hm).pow_const _
  convert (hi.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioc a b))).measurable using 1
  ext X
  rw [intervalIntegral.integral_of_le hab]
  refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
  simp [g,min_eq_left (ht.2.trans hb),max_eq_right (ha.trans ht.1.le)]

end OracleCount.Penalised.Local
