module

public import Penalised.Local
public import PaperLib.Probability.BrownianMotion.ReflectionHitting.ReflectionLaw
public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Constructions.Projective
import Mathlib.Tactic

/-! The stationary Wiener law on continuous paths, extended by zero at negative times. -/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Local

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private def extend (b : C(ℝ≥0, ℝ)) : Path :=
  ⟨fun t => b t.toNNReal, by fun_prop⟩

private theorem meas_extend : Measurable extend :=
  ContinuousMap.measurable_iff_eval.mpr fun t => ContinuousMap.measurable_eval t.toNNReal

private theorem fdd {X : Ω → C(ℝ≥0, ℝ)} (hm : Measurable X)
    (h : IsBrownianReal (fun t ω => X ω t) P) :
    IsProjectiveLimit (α := fun _ : ℝ≥0 => ℝ)
      (P.map (fun ω t => X ω t)) BrownianReal.projectiveFamily := by
  intro I
  have m : Measurable (fun ω t => X ω t) := measurable_pi_iff.mpr fun t => (ContinuousMap.measurable_eval t).comp hm
  rw [Measure.map_map I.measurable_restrict m]
  exact (h.hasLaw I).map_eq

private theorem same {X Y : Ω → C(ℝ≥0, ℝ)} (hx : Measurable X) (hy : Measurable Y)
    (h : IsBrownianReal (fun t ω => X ω t) P)
    (h' : IsBrownianReal (fun t ω => Y ω t) P) : P.map X = P.map Y := by
  have he := (fdd hx h).unique (fdd hy h')
  let e : C(ℝ≥0, ℝ) → ℝ≥0 → ℝ := fun b t => b t
  have hc : (inferInstance : MeasurableSpace C(ℝ≥0, ℝ)) =
      MeasurableSpace.comap e inferInstance := by
    rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval]
    change (⨆ t : ℝ≥0, MeasurableSpace.comap (fun b : C(ℝ≥0, ℝ) => b t) inferInstance) = MeasurableSpace.comap e (⨆ t : ℝ≥0, MeasurableSpace.comap
      (fun b : ℝ≥0 → ℝ => b t) inferInstance)
    rw [MeasurableSpace.comap_iSup]
    simp only [MeasurableSpace.comap_comp]; rfl
  ext A hA
  have hA' : MeasurableSet[MeasurableSpace.comap e inferInstance] A := hc ▸ hA
  obtain ⟨D, hD, rfl⟩ := hA'
  rw [Measure.map_apply hx hA, Measure.map_apply hy hA]
  have me : Measurable e := measurable_pi_iff.mpr fun t => ContinuousMap.measurable_eval t
  rw [← preimage_comp, ← preimage_comp, ← Measure.map_apply (me.comp hx) hD,
    ← Measure.map_apply (me.comp hy) hD]
  exact congrArg (fun ν : Measure (ℝ≥0 → ℝ) => ν D) he

private theorem stationary {X : Ω → C(ℝ≥0, ℝ)} (hm : Measurable X)
    (h : IsBrownianReal (fun t ω => X ω t) P) (n : ℕ) :
    MeasurePreserving (shift n) (P.map (extend ∘ X)) (P.map (extend ∘ X)) := by
  let Y : Ω → C(ℝ≥0, ℝ) := fun ω =>
    ⟨fun t => X ω (n + t) - X ω n, by fun_prop⟩
  have my : Measurable Y := by
    refine ContinuousMap.measurable_iff_eval.mpr fun t => ?_
    exact ((ContinuousMap.measurable_eval (n+t)).comp hm).sub
      ((ContinuousMap.measurable_eval (n:ℝ≥0)).comp hm)
  have he : shift n ∘ (extend ∘ X) = extend ∘ Y := by
    funext ω
    ext t
    change X ω (max t 0 + n).toNNReal - X ω (n : ℝ).toNNReal =
      X ω (n + t.toNNReal) - X ω n
    have h₁ : (max t 0 + n).toNNReal = n + t.toNNReal := by
      apply NNReal.eq
      simp [Real.coe_toNNReal', add_comm]
    rw [h₁]
    simp
  have ms : Measurable (shift n) := ContinuousMap.measurable_iff_eval.mpr fun t =>
    (ContinuousMap.measurable_eval (max t 0 + n)).sub (ContinuousMap.measurable_eval (n:ℝ))
  refine ⟨ms, ?_⟩
  rw [Measure.map_map ms (meas_extend.comp hm), he,
    ← Measure.map_map meas_extend my, ← Measure.map_map meas_extend hm,
    same my hm (h.shift n) h]

private theorem brownian_map {X : Ω → C(ℝ≥0, ℝ)} (hm : Measurable X)
    (h : IsBrownianReal (fun t ω => X ω t) P) :
    IsBrownianReal (fun t : ℝ≥0 => fun W : Path => W t) (P.map (extend ∘ X)) where
  cont := ae_of_all _ fun W => W.continuous.comp NNReal.continuous_coe
  hasLaw I := by
    have m : Measurable (fun W : Path => I.restrict (fun t : ℝ≥0 => W t)) :=
      I.measurable_restrict.comp (measurable_pi_iff.mpr fun t => ContinuousMap.measurable_eval _)
    refine ⟨m.aemeasurable, ?_⟩
    rw [Measure.map_map m (meas_extend.comp hm)]
    simpa [Function.comp_def, extend, Finset.restrict_def] using (h.hasLaw I).map_eq

private theorem max_sq [IsProbabilityMeasure P] {X : Ω → C(ℝ≥0, ℝ)}
    (hm : Measurable X) (hc : ∀ ω, X ω 0 = 0)
    (h : IsBrownianReal (fun t ω => X ω t) P) :
    Integrable (fun ω => processRunningMax (fun t ω => X ω t) 1 ω ^ 2) P := by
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
  have im : Integrable (fun x : ℝ => x^2) (P.map Z) := by
    rw [he, integrable_map_measure (by fun_prop) hmB.aemeasurable]
    exact ((h.hasLaw_eval 1).memLp IsGaussian.memLp_two_id).abs.integrable_sq
  exact im.comp_measurable hmZ

private theorem osc_meas : Measurable osc := by
  apply LowerSemicontinuous.measurable
  refine lowerSemicontinuous_ciSup (f := fun (x : Icc (0:ℝ) 1) (W : Path) =>
    |W x - W 0|) ?_ fun x => (by fun_prop : Continuous _).lowerSemicontinuous
  intro W
  exact (isCompact_range (show Continuous (fun x : Icc (0:ℝ) 1 => |W x - W 0|) by fun_prop)).bddAbove

private theorem osc_moment [IsProbabilityMeasure P] {X : Ω → C(ℝ≥0, ℝ)}
    (hm : Measurable X) (hc : ∀ ω, X ω 0 = 0)
    (h : IsBrownianReal (fun t ω => X ω t) P) :
    Integrable (fun W => osc W ^ 2) (P.map (extend ∘ X)) := by
  let B := fun (t : ℝ≥0) ω => X ω t
  let Y := fun ω => -(X ω)
  have hmY : Measurable Y := ContinuousMap.measurable_iff_eval.mpr fun t =>
    ((ContinuousMap.measurable_eval t).comp hm).neg
  have hcY : ∀ ω, Y ω 0 = 0 := fun ω => by simp [Y, hc]
  rw [integrable_map_measure ((osc_meas.pow_const 2).aestronglyMeasurable)
    (meas_extend.comp hm).aemeasurable]
  refine ((max_sq hm hc h).add (max_sq hmY hcY h.neg)).mono'
    (((osc_meas.pow_const 2).comp (meas_extend.comp hm)).aestronglyMeasurable) ?_
  filter_upwards with ω
  let W := extend (X ω)
  let p := processRunningMax B 1 ω
  let q := processRunningMax (-B) 1 ω
  change ‖osc W ^ 2‖ ≤ p ^ 2 + q ^ 2
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have ho : 0 ≤ osc W := by
    have hb : BddAbove (range (fun x : Icc (0:ℝ) 1 => |W x - W 0|)) :=
      (isCompact_range (by fun_prop : Continuous _)).bddAbove
    exact (abs_nonneg _).trans (le_ciSup hb ⟨0, le_rfl, zero_le_one⟩)
  have hu : osc W ≤ max p q := by
    apply ciSup_le
    intro t
    let s : ℝ≥0 := ⟨t, t.property.1⟩
    have hs : s ∈ Icc 0 (1:ℝ≥0) := ⟨bot_le, t.property.2⟩
    have ht : W t - W 0 = B s ω := by
      change X ω (t.val.toNNReal) - X ω (Real.toNNReal 0) = X ω s
      rw [Real.toNNReal_zero, hc, sub_zero]
      exact congrArg (X ω) (NNReal.eq (Real.coe_toNNReal _ t.property.1))
    rw [ht, abs_eq_max_neg]
    exact max_le_max
      (le_processRunningMax_of_mem_Icc (X := B) (ω := ω) (X ω).continuous hs)
      (le_processRunningMax_of_mem_Icc (X := -B) (ω := ω) (Y ω).continuous hs)
  refine (pow_le_pow_left₀ ho hu 2).trans ?_
  rcases max_choice p q with he|he
  · rw [he]; exact le_add_of_nonneg_right (sq_nonneg _)
  · rw [he]; exact le_add_of_nonneg_left (sq_nonneg _)

/-- A concrete Wiener law with stationary unit steps and square-integrable unit oscillation. -/
theorem exists_wiener : ∃ μ : Measure Path, IsProbabilityMeasure μ ∧
    IsBrownianReal (fun t : ℝ≥0 => fun W : Path => W t) μ ∧
    (∀ n : ℕ, MeasurePreserving (shift n) μ μ) ∧ Integrable (fun W => osc W ^ 2) μ := by
  let X : (ℕ → C(unitInterval, ℝ)) → C(ℝ≥0, ℝ) :=
    fun ω => ⟨fun t => gluedWienerProcess t ω, continuous_gluedWienerProcess ω⟩
  have hm : Measurable X := ContinuousMap.measurable_iff_eval.mpr measurable_gluedWienerProcess
  have h : IsBrownianReal (fun t ω => X ω t) stdWienerInfinitePi :=
    isBrownianReal_gluedWienerProcess
  exact ⟨stdWienerInfinitePi.map (extend ∘ X),
    ⟨by rw [Measure.map_apply (meas_extend.comp hm) MeasurableSet.univ, preimage_univ, measure_univ]⟩,
    brownian_map hm h, stationary hm h, osc_moment hm gluedWienerProcess_zero h⟩

end OracleCount.Penalised.Local
