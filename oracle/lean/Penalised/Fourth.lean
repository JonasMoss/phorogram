module

public import Penalised.Mean
import Mathlib.Tactic

/-! All natural moments of the unit oscillation by reflection in both signs. -/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Local

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private theorem max_pow (k : ℕ) [IsProbabilityMeasure P] {X : Ω → C(ℝ≥0, ℝ)}
    (hm : Measurable X) (hc : ∀ ω, X ω 0 = 0)
    (h : IsBrownianReal (fun t ω => X ω t) P) :
    Integrable (fun ω => processRunningMax (fun t ω => X ω t) 1 ω ^ k) P := by
  let B := fun (t : ℝ≥0) ω => X ω t
  let Z := processRunningMax B 1
  have hZ (ω) : 0 ≤ Z ω := (hc ω).symm.trans_le
    (le_processRunningMax_of_mem_Icc (X := B) (ω := ω) (X ω).continuous ⟨le_rfl, zero_le_one⟩)
  have hmZ : Measurable Z := by
    have mm : Measurable (fun b : C(ℝ≥0, ℝ) => ⨆ t : Icc (0:ℝ≥0) 1, b t) := by
      apply LowerSemicontinuous.measurable
      refine lowerSemicontinuous_ciSup ?_ fun t => (continuous_eval_const t.val).lowerSemicontinuous
      intro b
      exact (isCompact_range (b.continuous.comp continuous_subtypeVal)).bddAbove
    have e : Z = (fun b : C(ℝ≥0, ℝ) => ⨆ t : Icc (0:ℝ≥0) 1, b t) ∘ X := by
      funext ω
      change sSup ((X ω) '' Icc 0 1) = sSup (range (fun t : Icc (0:ℝ≥0) 1 => X ω t))
      rw [← range_domRestrict]; rfl
    rw [e]
    exact mm.comp hm
  have mb (t) : Measurable (B t) := (ContinuousMap.measurable_eval t).comp hm
  have hmB : Measurable (fun ω => |B 1 ω|) := by simpa only [Real.norm_eq_abs] using (mb 1).norm
  have he : P.map Z = P.map (fun ω => |B 1 ω|) := by
    apply Measure.ext_of_Ici
    intro a
    rw [Measure.map_apply hmZ measurableSet_Ici, Measure.map_apply hmB measurableSet_Ici]
    rcases le_total 0 a with h0|h0
    · exact (h.isFilteredPreBrownianReal_natural fun t => (mb t).stronglyMeasurable
        ).measure_le_processRunningMax_eq_abs (fun ω => (X ω).continuous) hc zero_lt_one h0
    · have e : Z ⁻¹' Ici a = univ := eq_univ_of_forall fun ω => h0.trans (hZ ω)
      have e' : (fun ω => |B 1 ω|) ⁻¹' Ici a = univ :=
        eq_univ_of_forall fun ω => h0.trans (abs_nonneg _)
      rw [e,e']
  have im : Integrable (fun x : ℝ => x^k) (P.map Z) := by
    rw [he, integrable_map_measure (by fun_prop) hmB.aemeasurable]
    have hm' := (h.hasLaw_eval 1).memLp (IsGaussian.memLp_id _ (k : ENNReal) (by simp))
    simpa only [Function.comp_def, Real.norm_eq_abs] using hm'.integrable_norm_pow'
  exact im.comp_measurable hmZ

private theorem meas_osc : Measurable osc := by
  apply LowerSemicontinuous.measurable
  refine lowerSemicontinuous_ciSup (f := fun (x : Icc (0:ℝ) 1) (W : Path) =>
    |W x - W 0|) ?_ fun x => (by fun_prop : Continuous _).lowerSemicontinuous
  intro W
  exact (isCompact_range (show Continuous (fun x : Icc (0:ℝ) 1 => |W x - W 0|) by fun_prop)).bddAbove


/-- Reflection gives all integer moments, including the fourth required for block variance. -/
theorem osc_pow_int (k : ℕ) : Integrable (fun W => osc W ^ k) wiener := by
  let X : Path → C(ℝ≥0, ℝ) := fun W => ⟨fun t => W t - W 0, by fun_prop⟩
  have hm : Measurable X := ContinuousMap.measurable_iff_eval.mpr fun t =>
    (ContinuousMap.measurable_eval (t:ℝ)).sub (ContinuousMap.measurable_eval (0:ℝ))
  have hc : ∀ W, X W 0 = 0 := by simp [X]
  have h : IsBrownianReal (fun t W => X W t) wiener := by
    simpa only [zero_add, NNReal.coe_zero, X, ContinuousMap.coe_mk] using wiener_brownian.shift 0
  let B := fun (t : ℝ≥0) ω => X ω t
  let Y := fun ω => -(X ω)
  have hmY : Measurable Y := ContinuousMap.measurable_iff_eval.mpr fun t =>
    ((ContinuousMap.measurable_eval t).comp hm).neg
  have hcY : ∀ ω, Y ω 0 = 0 := fun ω => by simp [Y, hc]
  refine ((max_pow k hm hc h).add (max_pow k hmY hcY h.neg)).mono'
    ((meas_osc.pow_const k).aestronglyMeasurable) ?_
  filter_upwards with W
  let p := processRunningMax B 1 W
  let q := processRunningMax (-B) 1 W
  change ‖osc W ^ k‖ ≤ p ^ k + q ^ k
  have hp : 0 ≤ p := (hc W).symm.trans_le
    (le_processRunningMax_of_mem_Icc (X := B) (ω := W) (X W).continuous ⟨le_rfl, zero_le_one⟩)
  have hq : 0 ≤ q := (hcY W).symm.trans_le
    (le_processRunningMax_of_mem_Icc (X := -B) (ω := W) (Y W).continuous ⟨le_rfl, zero_le_one⟩)
  have ho : 0 ≤ osc W := by
    have hb : BddAbove (range (fun x : Icc (0:ℝ) 1 => |W x - W 0|)) :=
      (isCompact_range (by fun_prop : Continuous _)).bddAbove
    exact (abs_nonneg _).trans (le_ciSup hb ⟨0, le_rfl, zero_le_one⟩)
  rw [Real.norm_of_nonneg (pow_nonneg ho k)]
  have hu : osc W ≤ max p q := by
    apply ciSup_le
    intro t
    let s : ℝ≥0 := ⟨t, t.property.1⟩
    have hs : s ∈ Icc 0 (1:ℝ≥0) := ⟨bot_le, t.property.2⟩
    rw [abs_eq_max_neg]
    exact max_le_max
      (le_processRunningMax_of_mem_Icc (X := B) (ω := W) (X W).continuous hs)
      (le_processRunningMax_of_mem_Icc (X := -B) (ω := W) (Y W).continuous hs)
  refine (pow_le_pow_left₀ ho hu k).trans ?_
  rcases max_choice p q with he|he
  · rw [he]; exact le_add_of_nonneg_right (pow_nonneg hq k)
  · rw [he]; exact le_add_of_nonneg_left (pow_nonneg hp k)

theorem fourth_int : Integrable (fun W => osc W ^ 4) wiener := osc_pow_int 4

end OracleCount.Penalised.Local
