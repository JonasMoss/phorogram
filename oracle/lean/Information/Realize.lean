module

public import Information.Selection
public import Information.Graph

@[expose] public section

/-! Realizing finite menus as information-constrained histogram estimators. -/
open MeasureTheory
namespace OracleCount.Information
open SharpRisk GeneralPilot
noncomputable section

/-- Achievable risk and information budgets. The observed description may
be a partition or any code determining the partition. -/
def fits (f : ℝ → ℝ) (n : ℕ) (budget risk : ℝ) : Prop :=
  ∃ (Y : Type) (_ : MeasurableSpace Y) (ρ : Measure ((Fin n → ℝ) × Y))
    (_ : IsProbabilityMeasure ρ) (bins : Y → Bins),
    ρ.fst = sampleLaw f n ∧ mutualInfo ρ ≠ ⊤ ∧ (∀ y, FreePartition (bins y)) ∧
    (∀ M, 0 < M → Measurable (fun z : (Fin n → ℝ) × Y =>
      score f (widthScale n) M z.1 (bins z.2))) ∧
    Integrable (scaledLoss (n := n) f bins) ρ ∧ (mutualInfo ρ).toReal ≤ budget ∧
    (∫ z, scaledLoss f bins z ∂ρ) ≤ risk

/-- Selecting a best histogram in a finite menu can be done at information
cost at most the logarithm of its size, without paying for empirical heights. -/
theorem fits_of_menu {f : ℝ → ℝ} {n : ℕ} {budget risk : ℝ}
    (hf : H1Density f) (hm : menuBound f n budget risk) : fits f n budget risk := by
  obtain ⟨k,hk,hcard,bins,y,hb,hy,hl,hs,hi,hr⟩ := menu_selection hf hm
  have := hf.prob
  let ρ := (sampleLaw f n).map fun X => (X, y X)
  have hG : Measurable (fun X => (X, y X)) := measurable_id.prodMk hy
  have hkl : mutualInfo ρ ≤ ENNReal.ofReal (Real.log k) := by
    simpa [ρ] using graph_info_le_log_card (μ := sampleLaw f n) hy
  refine ⟨Fin k, inferInstance, ρ, inferInstance, bins, ?_,
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hkl, hb, fun M _ => hs M, ?_, ?_, ?_⟩
  · exact (Measure.fst_map_prodMk (μ := sampleLaw f n) measurable_id hy).trans Measure.map_id
  · exact (integrable_map_measure hl.aestronglyMeasurable hG.aemeasurable).mpr hi
  · have hk' : 1 ≤ (k:ℝ) := by exact_mod_cast hk
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hkl).trans
      ((ENNReal.toReal_ofReal (Real.log_nonneg hk')).trans_le hcard)
  · unfold ρ
    rw [integral_map hG.aemeasurable hl.aestronglyMeasurable]
    exact hr

end
end OracleCount.Information
