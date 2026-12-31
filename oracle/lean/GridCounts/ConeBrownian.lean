module
public import GridCounts.ConeGlue
public import GridCounts.ConeOuterGuard
public import GridCounts.ConeTrialMeas
import Mathlib.Tactic

/-! # Uniform positive probability for the Brownian path event

Lemma 1 of oracle/notes/ratio-one-general.md, step 1. The central event
costs a fixed positive probability. The two outward guards together keep
at least a quarter of that probability, for every finite pair of lengths.
-/

open Set Filter MeasureTheory ProbabilityTheory OracleCount.PseudoRegular
open scoped NNReal
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}

/-- Cumulative path on [A,B] recentered at the local origin 0. -/
def relativePath (W : ℝ≥0 → Ω → ℝ) (A : ℝ) (ω : Ω) (z : ℝ) : ℝ :=
  W (z-A).toNNReal ω - W (-A).toNNReal ω

private theorem center_stationary (h : IsBrownianReal W P) {a : ℝ} (ha : 0 ≤ a)
    {C : Set C(unitInterval, ℝ)} (hC : MeasurableSet C) :
    P (windowMk h a 513 ⁻¹' C) = P (windowMk h 0 513 ⁻¹' C) := by
  rw [← Measure.map_apply (windowMk_meas _ _ _) hC,
    ← Measure.map_apply (windowMk_meas _ _ _) hC,
    windowMk_law h ha (by norm_num), windowMk_law h le_rfl (by norm_num)]

/-- A refinement of the core event keeps at least a quarter of its
probability after adjoining both guards, independently of their lengths. -/
theorem guarded_core (h : IsBrownianReal W P) {A B : ℝ} (hA : A < -256) (hB : 257 < B)
    {C : Set C(unitInterval, ℝ)} (hC : MeasurableSet C) (hs : C ⊆ centerTube) :
    ∃ F : Set Ω, MeasurableSet F ∧
      1/2 * P.real (windowMk h 0 513 ⁻¹' C) * (1/2) ≤ P.real F ∧
      ∀ᵐ ω ∂P, ω ∈ F → windowMk h (-256-A) 513 ω ∈ C ∧
        Continuous (relativePath W A ω) ∧ ∃ t, StrictTube (Icc A B) (relativePath W A ω) t := by
  have := (h.hasLaw_eval 0).isProbabilityMeasure
  let p := P.real (windowMk h 0 513 ⁻¹' C)
  have hp : 0 ≤ p := measureReal_nonneg
  let a := -256-A
  let b := B-257
  have ha : 0 < a := sub_pos.mpr hA
  have hb : 0 < b := sub_pos.mpr hB
  let F := {ω | windowMk h 0 a ω ∈ leftGuard a ∧ windowMk h a 513 ω ∈ C ∧
    windowMk h (a+513) b ω ∈ rightGuard b}
  have hf : MeasurableSet F := ((leftGuard_closed a).measurableSet.preimage
    (windowMk_meas h 0 a)).inter ((hC.preimage
      (windowMk_meas h a 513)).inter ((rightGuard_closed b).measurableSet.preimage
        (windowMk_meas h (a+513) b)))
  have hmass : 1/2 * p * (1/2) ≤ P.real F := by
    unfold F
    rw [measureReal_def, window_three_mul h ha (by norm_num) hb
      (leftGuard_closed a).measurableSet hC
      (rightGuard_closed b).measurableSet, center_stationary h ha.le hC,
      ENNReal.toReal_mul, ENNReal.toReal_mul]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (leftGuard_prob h le_rfl ha) hp)
      (rightGuard_prob h (by positivity) hb) (by norm_num) (by positivity)
  refine ⟨F,hf,hmass,?_⟩
  filter_upwards [h.cont, outer_ae h hA hB] with ω hc ho hw
  exact ⟨hw.2.1,(hc.comp (continuous_real_toNNReal.comp
      (continuous_id.sub continuous_const))).sub continuous_const,ho hw.1 (hs hw.2.1) hw.2.2⟩

/-- A measurable subset ensures that the path conditions hold pointwise
even for Brownian versions with exceptional discontinuous paths. -/
theorem strictTube_positive (h : IsBrownianReal W P) :
    ∃ p : ℝ, 0 < p ∧ ∀ A B : ℝ, A < -256 → 257 < B →
      ∃ E : Set Ω, MeasurableSet E ∧ p < P.real E ∧
        ∀ ω ∈ E, Continuous (relativePath W A ω) ∧
          ∃ t, StrictTube (Icc A B) (relativePath W A ω) t := by
  have := (h.hasLaw_eval 0).isProbabilityMeasure
  let p := P.real (windowMk h 0 513 ⁻¹' centerTube)
  have hp : 0 < p := ENNReal.toReal_pos (centerTube_positive h).ne' (measure_ne_top _ _)
  refine ⟨p/8,by positivity,?_⟩
  intro A B hA hB
  obtain ⟨F,hf,hmass,hgood⟩ := guarded_core h hA hB centerTube_closed.measurableSet (Subset.refl _)
  have he : ∀ᵐ ω ∂P, ω ∈ F → Continuous (relativePath W A ω) ∧
      ∃ t, StrictTube (Icc A B) (relativePath W A ω) t := by
    filter_upwards [hgood] with ω hw hF using (hw hF).2
  change 1/2 * p * (1/2) ≤ _ at hmass
  obtain ⟨Z,hZ,hm,hz⟩ := exists_measurable_superset_of_null (ae_iff.mp he)
  refine ⟨F \ Z,hf.diff hm,?_,fun ω hw => Classical.byContradiction fun hn => hw.2 (hZ fun h => hn (h hw.1))⟩
  have eq : F \ Z =ᵐ[P] F := by
    filter_upwards [show ∀ᵐ ω ∂P, ω ∉ Z by simpa [ae_iff] using hz] with ω hw
    simp [hw]
  rw [measureReal_congr eq]
  linarith only [hp, hmass]

end OracleCount.GridCone
