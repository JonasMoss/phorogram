module
public import GridCounts.PathEmpirical
import Mathlib.Tactic

/-! # The joint law of the local record and the restricted bridge

For oracle/notes/ratio-one-general.md, §4. Keep the entire record so that
the resulting coupling can later be conditioned on the observed counts.
-/

open MeasureTheory ProbabilityTheory Set Filter Real
open scoped NNReal ENNReal Topology Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open GeneralPilot

variable {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {W : ℝ≥0 → Ω → ℝ} {f : ℝ → ℝ} {n : ℕ} {X : Ω → Fin n → ℝ}
  {l r T d e : ℝ}

theorem path_empirical_joint (hf : H1Density f) (hn : 0 < n) (ht : 0 < T)
    (hc : T^3 = (n:ℝ)) (hl : 0 ≤ l) (hr : r ≤ 1)
    (u : ι → ℝ) (hu : ∀ i, u i ∈ Icc l r)
    (hX : MeasurePreserving X μ (iidLaw (densLaw f) n)) (hw : IsBrownianReal W μ)
    (hk : μ.real {ω | ∃ t ∈ Icc (0:ℝ) 1, d < |bridgeError f (X ω) (fun s => W s ω) t|} ≤ e) :
    ∃ M : Measure (LocalPoints × (ι → ℝ)), IsProbabilityMeasure M ∧
      M.fst = (iidLaw (densLaw f) n).map (fun x => localRecord (Ico l r) (draw n x)) ∧
      M.snd = μ.map (fun ω => pathScale T (bridgeVector W (probClock f l) (probClock f ∘ u) ω)) ∧
      M.real (pathMiss (densLaw f) n T l u (2*d/T)) ≤ e := by
  let F := fun x => localRecord (Ico l r) (draw n x)
  let G := fun ω => pathScale T (bridgeVector W (probClock f l) (probClock f ∘ u) ω)
  have hF : Measurable F := (measurable_localRecord measurableSet_Ico).comp (measurable_draw n)
  have hG : AEMeasurable G μ :=
    (measurable_pathScale T).comp_aemeasurable (bridgeVector_ae hw _ _)
  have hFG : AEMeasurable (fun ω => (F (X ω),G ω)) μ :=
    (hF.comp hX.measurable).aemeasurable.prodMk hG
  refine ⟨_,(Measure.isProbabilityMeasure_map_iff hFG).mpr inferInstance,?_,?_,?_⟩
  · rw [Measure.fst,measurable_fst.aemeasurable.map_map_of_aemeasurable hFG,
      ← hX.map_eq,Measure.map_map hF hX.measurable]
    rfl
  · rw [Measure.snd,measurable_snd.aemeasurable.map_map_of_aemeasurable hFG]
    rfl
  · rw [map_measureReal_apply_of_aemeasurable hFG (measurableSet_pathMiss ..)]
    exact (measureReal_mono (fun ω h => bridge_window_miss hf hn ht hc hl hr (X ω) W u hu h)).trans hk

end OracleCount.GridCone
