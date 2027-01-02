module
public import GridCounts.StableGaussianShell
import Mathlib.Tactic

/-! # Integrating the opposite-shift fibers

For oracle/notes/ratio-one-general.md §8, hypothesis (J).
Restrict the basepoint in one coordinate to an interval of measure one.
After a translation, each vector contributes on a unit interval of shifts.
-/

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {k : ℕ} {i : Fin k} {δ : ℝ → Fin k → ℝ}

theorem stable_fiber_integral (hd : Measurable δ) (hi : ∀ z, δ z i = z)
    {f : (Fin k → ℝ) → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ v in {v : Fin k → ℝ | v i ∈ Icc (0:ℝ) 1}, ∫⁻ z, f (v+δ z)) = ∫⁻ v, f v := by
  let A := {v : Fin k → ℝ | v i ∈ Icc (0:ℝ) 1}
  have hA : MeasurableSet A := measurableSet_Icc.preimage (measurable_pi_apply i)
  let B := fun z : ℝ => {v : Fin k → ℝ | v i-z ∈ Icc (0:ℝ) 1}
  have hs (z : ℝ) : (∫⁻ v in A, f (v+δ z)) = ∫⁻ v, (B z).indicator f v := by
    rw [← lintegral_indicator hA,← lintegral_add_right_eq_self ((B z).indicator f) (δ z)]
    refine lintegral_congr fun v => ?_
    simp [Set.indicator,A,B,hi]
  have hb : MeasurableSet {p : ℝ × (Fin k → ℝ) | p.2 i-p.1 ∈ Icc (0:ℝ) 1} :=
    measurableSet_Icc.preimage (by fun_prop)
  have hg : Measurable (Function.uncurry fun z v => (B z).indicator f v) :=
    (hf.comp measurable_snd).indicator hb
  rw [lintegral_lintegral_swap]
  · change (∫⁻ z, ∫⁻ v in A, f (v+δ z)) = _
    simp_rw [hs]
    rw [lintegral_lintegral_swap hg.aemeasurable]
    refine lintegral_congr fun v => ?_
    have hfun : (fun z => (B z).indicator f v) =
        (Icc (v i-1) (v i)).indicator (fun _ => f v) := by
      ext1 z
      have he : v ∈ B z ↔ z ∈ Icc (v i-1) (v i) := by
        simp only [B,mem_ofPred_eq,mem_Icc]
        constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]
      simp only [Set.indicator,he]
    rw [hfun,lintegral_indicator measurableSet_Icc,setLIntegral_const,Real.volume_Icc]
    simp
  · exact (hf.comp (measurable_fst.add (hd.comp measurable_snd))).aemeasurable

theorem stable_fiber_compare {E F : Set (Fin k → ℝ)} (he : MeasurableSet E)
    (hf : MeasurableSet F) (hd : Measurable δ) (hi : ∀ z, δ z i = z)
    {g : (Fin k → ℝ) → ℝ≥0∞} (hg : Measurable g) {K : ℝ≥0∞} (hK : K ≠ ⊤)
    (h : ∀ v : Fin k → ℝ, (∫⁻ z in {z | v+δ z ∈ E}, g (v+δ z)) ≤
      K * ∫⁻ z in {z | v+δ z ∈ F}, g (v+δ z)) :
    (∫⁻ v in E, g v) ≤ K * ∫⁻ v in F, g v := by
  rw [← lintegral_indicator he,← lintegral_indicator hf,← stable_fiber_integral hd hi
    (hg.indicator he),← stable_fiber_integral hd hi (hg.indicator hf),
    ← lintegral_const_mul' _ _ hK]
  refine lintegral_mono fun v => ?_
  have htrans : Measurable (fun z => v+δ z) := hd.const_add v
  have h' := h v
  have hE : MeasurableSet {z | v+δ z ∈ E} := he.preimage htrans
  have hF : MeasurableSet {z | v+δ z ∈ F} := hf.preimage htrans
  rw [← lintegral_indicator hE,← lintegral_indicator hF] at h'
  exact h'

end OracleCount.GridCone
