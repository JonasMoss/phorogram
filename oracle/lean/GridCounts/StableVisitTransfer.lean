module
public import GridCounts.StableVisitMove
import Mathlib.Tactic

/-! # Transferring a Gaussian event by a volume-preserving map

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Compare the densities only on the source event. The whole preimage
of the target event then bounds the integral of the moved density.
-/

open Real MeasureTheory
open scoped NNReal
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

theorem visit_transfer {k : ℕ} {u δ : ℝ} {F : (Fin k → ℝ) → (Fin k → ℝ)}
    {A B : Set (Fin k → ℝ)} (hu : 0 < u) (hf : MeasurePreserving F volume volume)
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hm : Set.MapsTo F A B)
    (hd : ∀ v ∈ A, normalDensity 0 (fun _ => u.toNNReal) v ≤
      exp δ * normalDensity 0 (fun _ => u.toNNReal) (F v)) :
    let μ := normalProduct (0 : Fin k → ℝ) (fun _ => u.toNNReal)
    μ.real A ≤ exp δ * μ.real B := by
  let w : Fin k → ℝ≥0 := fun _ => u.toNNReal
  have hw : ∀ i, 0 < w i := fun _ => toNNReal_pos.mpr hu
  have hi := normalDensity_integrable 0 hw
  have hi' := (hf.integrable_comp hi.aestronglyMeasurable).mpr hi
  have he := setIntegral_map (μ:=volume) hB (measurable_normalDensity 0 w).aestronglyMeasurable
    hf.measurable.aemeasurable
  rw [hf.map_eq] at he
  dsimp only
  rw [normalProduct_apply 0 hw hA,normalProduct_apply 0 hw hB,he]
  refine (setIntegral_mono_on hi.integrableOn (hi'.const_mul (exp δ)).integrableOn hA hd).trans ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (setIntegral_mono_set hi'.integrableOn
    (ae_of_all _ fun _ => normalDensity_nonneg _ _ _) (ae_of_all _ fun _ hv => hm hv)) (exp_pos δ).le

end OracleCount.GridCone
