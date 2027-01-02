module
public import CountClt.Efron
public import GridCounts.LocalSlide
import Mathlib.Tactic

/-! # Redrawing a fixed set of iid observations

For oracle/notes/ratio-one-general.md, §4, Lemma 4. Exchange coordinates
with an independent copy to condition on all the remaining coordinates.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

theorem local_test_integrable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {F : Ω → ℝ} (hm : Measurable F)
    (h : ∀ z, F z ∈ Icc (0:ℝ) 1) : Integrable F P :=
  Integrable.of_bound hm.aestronglyMeasurable 1 (.of_forall fun z => by
    rw [Real.norm_eq_abs, abs_of_nonneg (h z).1]
    exact (h z).2)

variable {n : ℕ} (Q : Measure ℝ) [IsProbabilityMeasure Q] {F : (Fin n → ℝ) → ℝ}

def refresh (J : Finset (Fin n)) (Z W : Fin n → ℝ) (i : Fin n) :=
  if i ∈ J then W i else Z i

theorem integral_refresh (J : Finset (Fin n)) (hm : Measurable F)
    (h : ∀ Z, F Z ∈ Icc (0:ℝ) 1) :
    (∫ Z, F Z ∂iidLaw Q n) = ∫ Z, ∫ W, F (refresh J Z W) ∂iidLaw Q n ∂iidLaw Q n := by
  have hp : MeasurePreserving (fun z : (Fin n → ℝ) × (Fin n → ℝ) => refresh J z.1 z.2)
      ((iidLaw Q n).prod (iidLaw Q n)) (iidLaw Q n) :=
    measurePreserving_fst.comp (CLT.swapOn_preserving (fun _ : Fin n => Q) J)
  have hi := local_test_integrable (P := (iidLaw Q n).prod (iidLaw Q n))
    (hm.comp hp.measurable) (fun z => h _)
  have he := integral_map (μ := (iidLaw Q n).prod (iidLaw Q n))
    hp.measurable.aemeasurable hm.aestronglyMeasurable
  rw [hp.map_eq] at he
  exact he.trans (integral_prod _ hi)

theorem integral_refresh_one (i : Fin n) (hm : Measurable F)
    (h : ∀ Z, F Z ∈ Icc (0:ℝ) 1) :
    (∫ Z, F Z ∂iidLaw Q n) = ∫ Z, ∫ t, F (Function.update Z i t) ∂Q ∂iidLaw Q n := by
  rw [integral_refresh Q {i} hm h]
  refine integral_congr_ae (.of_forall fun Z => ?_)
  have hp := measurePreserving_eval (fun _ : Fin n => Q) i
  have hg : Measurable (fun t : ℝ => F (Function.update Z i t)) := by fun_prop
  have he := integral_map (μ := Measure.pi fun _ : Fin n => Q) hp.measurable.aemeasurable hg.aestronglyMeasurable
  rw [hp.map_eq] at he
  dsimp only
  rw [he]
  exact integral_congr_ae (.of_forall fun W =>
    congrArg F (CLT.swapOn_singleton (Ω := fun _ : Fin n => ℝ) i (Z,W)))

end OracleCount.GridCone
