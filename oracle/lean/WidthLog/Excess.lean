module
public import HistogramAIC.PowerBound
public import Penalised.Fourth
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Tactic

/-! The oscillation of Brownian motion on [0,1] has a Gaussian tail. -/
open MeasureTheory ProbabilityTheory Set
open scoped NNReal
noncomputable section
@[expose] public section
namespace OracleCount.WidthLog
open Penalised.Local

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- By reflection the running maximum has the law of |W(1)|. -/
theorem max_comp [IsProbabilityMeasure P] {X : Ω → C(ℝ≥0, ℝ)}
    (hm : Measurable X) (hc : ∀ ω, X ω 0 = 0)
    (h : IsBrownianReal (fun t ω => X ω t) P) {F : ℝ → ℝ} (hF : Measurable F)
    (hi : Integrable (fun x => F |x|) (gaussianReal 0 1)) :
    Integrable (fun ω => F (processRunningMax (fun t ω => X ω t) 1 ω)) P := by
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
  have im : Integrable F (P.map Z) := by
    rw [he, integrable_map_measure hF.aestronglyMeasurable hmB.aemeasurable]
    have h1 := h.hasLaw_eval 1
    rw [← h1.map_eq] at hi
    exact (integrable_map_measure (hF.comp measurable_norm).aestronglyMeasurable
      (mb 1).aemeasurable).mp hi
  exact im.comp_measurable hmZ

theorem osc_measurable : Measurable osc := by
  apply LowerSemicontinuous.measurable
  refine lowerSemicontinuous_ciSup (f := fun (x : Icc (0:ℝ) 1) (W : Path) =>
    |W x - W 0|) ?_ fun x => (by fun_prop : Continuous _).lowerSemicontinuous
  intro W
  exact (isCompact_range (show Continuous (fun x : Icc (0:ℝ) 1 => |W x - W 0|) by fun_prop)).bddAbove


theorem osc_exp : ∃ a : ℝ, 0 < a ∧ Integrable (fun W => Real.exp (a*osc W^2)) wiener := by
  obtain ⟨a,ha,hi⟩ := IsGaussian.exists_integrable_exp_sq (gaussianReal 0 1)
  refine ⟨a,ha,?_⟩
  let F := fun x : ℝ => Real.exp (a*x^2)
  have hF : Measurable F := by unfold F; fun_prop
  have hi' : Integrable (fun x => F |x|) (gaussianReal 0 1) := by simpa [F] using hi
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
  refine ((max_comp hm hc h hF hi').add (max_comp hmY hcY h.neg hF hi')).mono'
    (hF.comp osc_measurable).aestronglyMeasurable ?_
  filter_upwards with W
  let p := processRunningMax B 1 W
  let q := processRunningMax (-B) 1 W
  change ‖F (osc W)‖ ≤ F p + F q
  have ho := HistogramAIC.Linear.osc_nonneg W
  have hu : osc W ≤ max p q := by
    apply ciSup_le
    intro t
    let s : ℝ≥0 := ⟨t, t.property.1⟩
    have hs : s ∈ Icc 0 (1:ℝ≥0) := ⟨bot_le, t.property.2⟩
    rw [abs_eq_max_neg]
    exact max_le_max
      (le_processRunningMax_of_mem_Icc (X := B) (ω := W) (X W).continuous hs)
      (le_processRunningMax_of_mem_Icc (X := -B) (ω := W) (Y W).continuous hs)
  have hx (x : ℝ) : 0 ≤ F x := (Real.exp_pos _).le
  rw [Real.norm_of_nonneg (hx _)]
  have h1 : F (osc W) ≤ F (max p q) := Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ho hu 2) ha.le)
  refine h1.trans ?_
  rcases max_choice p q with he|he <;> rw [he] <;> linarith [hx p,hx q]

theorem excess_int (y : ℝ) : Integrable (fun W => max (osc W^2-y) 0) wiener :=
  (sq_integrable.sub (integrable_const y)).sup (integrable_const 0)

/-- The part of the squared oscillation above a level y has an exponentially small mean. -/
theorem excess_small : ∃ a K : ℝ, 0 < a ∧ 0 < K ∧
    ∀ y : ℝ, (∫ W, max (osc W^2-y) 0 ∂wiener) ≤ K*Real.exp (-a*y) := by
  obtain ⟨a,ha,hi⟩ := osc_exp
  have h0 : 0 ≤ ∫ W, Real.exp (a*osc W^2) ∂wiener := integral_nonneg fun _ => (Real.exp_pos _).le
  refine ⟨a,(1/a)*(∫ W, Real.exp (a*osc W^2) ∂wiener)+1,ha,by positivity,fun y => ?_⟩
  have h := integral_mono (excess_int y) (hi.const_mul (1/a*Real.exp (-a*y))) fun W => by
    simp only
    have e : Real.exp (-a*y)*Real.exp (a*osc W^2) = Real.exp (a*(osc W^2-y)) := by
      rw [← Real.exp_add]; ring_nf
    rw [mul_assoc,e]
    refine max_le ?_ (by positivity)
    have := Real.add_one_le_exp (a*(osc W^2-y))
    rw [one_div,le_inv_mul_iff₀ ha]; linarith
  rw [integral_const_mul] at h
  have := Real.exp_pos (-a*y)
  linarith

end OracleCount.WidthLog
