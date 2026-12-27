module

public import HaarRisk.KnotRefitProb
import Mathlib.Tactic

/-! # A strict gap for independent refitting

See oracle/notes/knot-noise.md, "A uniform gap for independent refitting".
Work with the conditional cost B + m. All bounds are uniform over data-chosen
floors and nonnegative prices. -/

noncomputable section
@[expose] public section
namespace OracleCount.Knot.Free.Refit
open MeasureTheory ProbabilityTheory Set ListGap
open scoped NNReal ENNReal
universe u

def refit (B : Bins) : ℝ := bias B + B.card

/-- One measurable event works for all fits. Keeping the deficit on the
left also covers approximate maximisers. -/
theorem independent {d : ℝ} (hd : 0 < d) (hd3 : d^3 = 6) :
    ∃ c A : ℝ, 0 < c ∧ 0 < A ∧
      ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        (W : ℝ≥0 → Ω → ℝ), IsPreBrownianReal W P → (∀ ω, Continuous (W · ω)) →
        (∀ t, Measurable (W t)) → ∀ L : ℝ, A ≤ L →
        ∃ E : Set Ω, MeasurableSet E ∧ 1-A/L ≤ P.real E ∧
        ∀ ω ∈ E, ∀ (δ p : ℝ) (B : Bins), 0 < δ → 0 ≤ p → Valid δ L B →
          (3/(2*d)+c)*L ≤ refit B + deficit (path W ω) δ L p B := by
  obtain ⟨c,A,hc,ha,H⟩ := uniform_band.{u} hd
  refine ⟨c,A,hc,ha,?_⟩
  intro Ω m P hP W hw hct hm L hL
  let S := {ω | ¬ Holds (band d) L c (path W ω)}
  have hM := measurableSet_toMeasurable P S
  refine ⟨(toMeasurable P S)ᶜ,hM.compl,?_,?_⟩
  · rw [probReal_compl_eq_one_sub hM,Measure.real_def,measure_toMeasurable]
    exact sub_le_sub_left (H W hw hct hm L hL) _
  intro ω hω δ p B hδ hp hB
  have hg : Holds (band d) L c (path W ω) := by
    by_contra h
    exact hω (subset_toMeasurable P S h)
  have he := (hg δ p B hδ hp hB).1 d (by constructor <;> linarith)
  rw [refit_eq hd hd3 hB (ha.le.trans hL)] at he
  unfold refit
  linarith only [he]

/-- Extended expectations permit arbitrary random floors, even if the
selected count is not integrable. -/
theorem independent_mean {d : ℝ} (hd : 0 < d) (hd3 : d^3 = 6) :
    ∃ c A : ℝ, 0 < c ∧ 0 < A ∧
      ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        (W : ℝ≥0 → Ω → ℝ), IsPreBrownianReal W P → (∀ ω, Continuous (W · ω)) →
        (∀ t, Measurable (W t)) → ∀ L : ℝ, A ≤ L →
        ∀ (δ p : Ω → ℝ) (B : Ω → Bins), (∀ ω, 0 < δ ω) → (∀ ω, 0 ≤ p ω) →
        (∀ ω, Valid (δ ω) L (B ω)) → Measurable (fun ω => refit (B ω)) →
        ENNReal.ofReal ((3/(2*d)+c)*(L-A)) ≤
          (∫⁻ ω, ENNReal.ofReal (refit (B ω)) ∂P) +
          ∫⁻ ω, ENNReal.ofReal (deficit (path W ω) (δ ω) L (p ω) (B ω)) ∂P := by
  obtain ⟨c,A,hc,ha,H⟩ := independent.{u} hd hd3
  refine ⟨c,A,hc,ha,?_⟩
  intro Ω m P hP W hw hct hm L hL δ p B hδ hp hB hb
  obtain ⟨E,hE,hprob,he⟩ := H W hw hct hm L hL
  let r := 3/(2*d)+c
  have hr : 0 < r := by unfold r; positivity
  have hl := ha.trans_le hL
  rw [← lintegral_add_left hb.ennreal_ofReal]
  have hle : r*(L-A) ≤ r*L*P.real E := by
    rw [show r*(L-A) = r*L*(1-A/L) by field_simp]
    exact mul_le_mul_of_nonneg_left hprob (by positivity)
  refine le_trans (ENNReal.ofReal_le_ofReal hle) ?_
  rw [ENNReal.ofReal_mul (by positivity : 0 ≤ r*L),Measure.real_def,
    ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have heq : (∫⁻ ω, E.indicator (fun _ => ENNReal.ofReal (r*L)) ω ∂P) =
      ENNReal.ofReal (r*L) * P E := by
    rw [lintegral_indicator hE,lintegral_const,Measure.restrict_apply MeasurableSet.univ,
      univ_inter]
  rw [← heq]
  apply lintegral_mono
  intro ω
  by_cases hω : ω ∈ E
  · rw [indicator_of_mem hω]
    exact (ENNReal.ofReal_le_ofReal (he ω hω _ _ _ (hδ ω) (hp ω) (hB ω))).trans
      ENNReal.ofReal_add_le
  · rw [indicator_of_notMem hω]
    exact bot_le

end OracleCount.Knot.Free.Refit
