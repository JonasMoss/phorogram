module
public import GridCounts.PathBridgeResidual
public import GridCounts.PathNormal
import Mathlib.Tactic

/-! # Domination of the window law of a Brownian bridge

For oracle/notes/ratio-one-general.md, §4, Gaussian approximation.
Only the scalar endpoint law changes between the two processes.
Restoring the chord preserves domination and costs no grid factor.
-/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι] {μ : Measure Ω}
  {W : ℝ≥0 → Ω → ℝ} {a b : ℝ}

private theorem path_add_chord (h : IsPreBrownianReal W μ) (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b ≤ 1) (u : ι → ℝ) (hu : ∀ i, u i ∈ Icc a b) (c : ℝ) :
    ((μ.map (fun ω i => pathResidual W a b (u i) ω)).prod
      (gaussianReal 0 ((b-a)*(1-c) - c*(b-a-c)).toNNReal)).map
      (fun z i => z.1 i + (u i-a)/(b-a) * z.2) =
    μ.map (fun ω i => W (u i).toNNReal ω - W a.toNNReal ω -
      ((u i-a)/(b-a)*c) * W 1 ω) := by
  have := h.isGaussianProcess.isProbabilityMeasure
  have hr : AEMeasurable (fun ω i => pathResidual W a b (u i) ω) μ :=
    AEMeasurable.of_eval fun i => pathResidual_meas h _ _ _
  have he := (pathEndpoint_gaussian h a b c).aemeasurable
  have hf : Measurable (fun (z : (ι → ℝ) × ℝ) i => z.1 i + (u i-a)/(b-a) * z.2) := by fun_prop
  rw [← pathEndpoint_law h ha hab hb c,
    ← (pathResidual_indep h ha hb c u hu).map_prod_eq_prod_map_map hr he,
    hf.aemeasurable.map_map_of_aemeasurable (hr.prodMk he)]
  congr 1
  funext ω i
  simp only [Function.comp_apply,pathResidual,pathEndpoint,windowIncrement,Pi.sub_apply]
  ring

theorem path_bridge_domination (hW : IsBrownianReal W μ) (ha : 0 ≤ a)
    (hab : a ≤ b) (hb : b ≤ 1) (hp : b-a < 1) (u : ι → ℝ) (hu : ∀ i, u i ∈ Icc a b) :
    ENNReal.ofReal (1-(b-a)) •
      μ.map (fun ω i => W (u i).toNNReal ω - W a.toNNReal ω - (u i-a)*W 1 ω) ≤
      μ.map (fun ω i => W (u i).toNNReal ω - W a.toNNReal ω) := by
  have h := hW.toIsPreBrownianReal
  have hs (i : ι) : (u i-a)/(b-a)*(b-a) = u i-a := by
    rcases hab.eq_or_lt with rfl|hl
    · simp [(hu i).1.antisymm (hu i).2]
    exact div_mul_cancel₀ _ (sub_pos.mpr hl).ne'
  have h1 := path_add_chord h ha hab hb u hu (b-a)
  have h2 := path_add_chord h ha hab hb u hu 0
  simp only [sub_self,mul_zero,sub_zero,hs] at h1
  simp only [sub_zero,zero_mul,mul_zero,mul_one] at h2
  have hf : Measurable (fun (z : (ι → ℝ) × ℝ) i => z.1 i + (u i-a)/(b-a) * z.2) := by fun_prop
  rw [← h1,← h2,← Measure.map_smul _ hf.aemeasurable,← Measure.prod_smul_right]
  exact Measure.map_mono (Measure.prod_mono le_rfl (path_normal_dom (sub_nonneg.mpr hab) hp)) hf

end OracleCount.GridCone
