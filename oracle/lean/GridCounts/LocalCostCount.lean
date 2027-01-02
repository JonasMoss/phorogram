module
public import Count.Splitting
import Mathlib.Tactic

/-! # Mean number of observations in the windows

For oracle/notes/ratio-one-general.md, §4, Lemma 4. Each of the n
independent coordinates contributes an indicator of mean P(A).
-/

open MeasureTheory Set
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

theorem countIn_iid {P : Measure ℝ} [IsProbabilityMeasure P] {A : Set ℝ}
    (ha : MeasurableSet A) (n : ℕ) :
    Integrable (fun X => (countIn A (draw n X) : ℝ)) (iidLaw P n) ∧
    (∫ X, (countIn A (draw n X) : ℝ) ∂iidLaw P n) = n * P.real A := by
  let g := A.indicator (fun _ => (1:ℝ))
  have hg : Integrable g P := (integrable_const _).indicator ha
  have hm : (∫ t, g t ∂P) = P.real A := by
    simp [g,integral_indicator ha]
  let I := fun (i : Fin n) (X : Fin n → ℝ) => g (X i)
  have hi (i : Fin n) : Integrable (I i) (iidLaw P n) :=
    (measurePreserving_eval (fun _ : Fin n => P) i).integrable_comp_of_integrable hg
  have he (i : Fin n) : (∫ X, I i X ∂iidLaw P n) = P.real A :=
    (integral_comp_eval (μ := fun _ : Fin n => P) (i := i) hg.aestronglyMeasurable).trans hm
  have eq : (fun X => (countIn A (draw n X) : ℝ)) = fun X => ∑ i, I i X := by
    funext X
    simp only [countIn,draw,Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : X i ∈ A <;> simp [I,g,h]
  rw [eq]
  refine ⟨integrable_finsetSum _ fun i _ => hi i,?_⟩
  rw [integral_finsetSum _ (fun i _ => hi i)]
  simp [he]

end OracleCount.GridCone
