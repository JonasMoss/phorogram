module

public import BrownianRange.Arc
import Mathlib.Tactic

/-! # The probability that Brownian motion keeps its sign

Brownian motion has no zero on [σ,τ] with probability exactly 2·arcsin(√(σ/τ))/π. The upper bound for
one sign is `BrownianRange.stay`. -/

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology NNReal ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.WeakTrend

open Penalised.Local (Path wiener wiener_brownian)
open Penalised.Extreme.Fast.ScanGaussian (advance advance_meas past_future)
open TauCeti.Probability

variable {α σ τ : ℝ}

/-- An open cone of half angle α has standard Gaussian mass at least α/π. -/
theorem cone_ge (h0 : 0 < α) (h1 : α < π) : ENNReal.ofReal (α/π) ≤
    ((gaussianReal 0 1).prod (gaussianReal 0 1)) {p | cos α * |p.2| < sin α * p.1} := by
  set μ := (gaussianReal 0 1).prod (gaussianReal 0 1)
  have hm : MeasurableSet {p : ℝ × ℝ | cos α * |p.2| < sin α * p.1} :=
    measurableSet_lt (by fun_prop) (by fun_prop)
  have hneg : MeasurePreserving (fun p : ℝ × ℝ => (-p.1, p.2)) μ μ := by
    refine MeasurePreserving.prod ⟨measurable_neg, ?_⟩ (MeasurePreserving.id _)
    simpa using gaussianReal_map_neg (μ := 0) (v := 1)
  have hc := BrownianRange.cone (α := π-α) (by linarith)
  have hA : MeasurableSet {p : ℝ × ℝ | cos (π-α) * |p.2| ≤ sin (π-α) * p.1} :=
    measurableSet_le (by fun_prop) (by fun_prop)
  rw [← hneg.measure_preimage hA.nullMeasurableSet] at hc
  have e : (fun p : ℝ × ℝ => (-p.1, p.2)) ⁻¹' {p | cos (π-α) * |p.2| ≤ sin (π-α) * p.1} =
      {p | cos α * |p.2| < sin α * p.1}ᶜ := by
    ext p
    simp only [mem_preimage, mem_ofPred_eq, mem_compl_iff, not_lt, cos_pi_sub, sin_pi_sub]
    constructor <;> intro h <;> linarith
  rw [e, prob_compl_eq_one_sub hm] at hc
  rw [tsub_le_iff_right] at hc
  have h2 : ENNReal.ofReal (α/π) + ENNReal.ofReal ((π-α)/π) = 1 := by
    rw [← ENNReal.ofReal_add (by positivity) (div_nonneg (by linarith) pi_pos.le), ← add_div,
      add_sub_cancel, div_self pi_pos.ne', ENNReal.ofReal_one]
  rw [← h2, add_comm (ENNReal.ofReal ((π-α)/π))] at hc
  exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp hc

/-- Minus the increments from time 0. -/
def fall (t : ℝ≥0) (q : Path) : ℝ := -(q t - q 0)

theorem fall_filtered : ∃ ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace Path),
    IsFilteredPreBrownianReal ℱ fall wiener := by
  have h := (wiener_brownian.shift 0).toIsPreBrownianReal.neg
  have e : -(fun (t : ℝ≥0) (W : Path) => W ((0+t : ℝ≥0):ℝ) - W ((0:ℝ≥0):ℝ)) = fall := by
    funext t W; simp [fall]
  rw [e] at h
  exact ⟨_, h.isFilteredPreBrownianReal_natural fun t => (((ContinuousMap.measurable_eval _).sub
    (ContinuousMap.measurable_eval _)).neg).stronglyMeasurable⟩

/-- Brownian motion is positive on [σ,τ] with probability at least arcsin(√(σ/τ))/π. -/
theorem stay_ge (hσ : 0 < σ) (hτ : σ < τ) : ENNReal.ofReal (arcsin √(σ/τ)/π) ≤
    wiener {W : Path | ∀ t ∈ Icc σ τ, 0 < W t} := by
  have hT := sub_pos.2 hτ
  have hτ0 := hσ.trans hτ
  let T : ℝ≥0 := (τ-σ).toNNReal
  have hT' : 0 < T := Real.toNNReal_pos.2 hT
  obtain ⟨ℱ, hF⟩ := fall_filtered
  have hcont (q : Path) : Continuous fun t => fall t q := by unfold fall; fun_prop
  have d0 (q : Path) : fall 0 q = 0 := by simp [fall]
  have hr := Penalised.Extreme.Fast.ScanReflection.reflection hF hcont d0 hT'
  have hM : Measurable (processRunningMax fall T) :=
    (Penalised.Extreme.Fast.ScanReflection.adapted_max hF hcont T).mono (ℱ.le T) le_rfl
  have hE : MeasurableSet {p : ℝ × Path | processRunningMax fall T p.2 < p.1} :=
    measurableSet_lt (hM.comp measurable_snd) measurable_fst
  have hsub : (fun W : Path => (W σ, advance σ W)) ⁻¹' {p | processRunningMax fall T p.2 < p.1} ⊆
      {W : Path | ∀ t ∈ Icc σ τ, 0 < W t} := by
    intro W hW t ht
    change processRunningMax fall T (advance σ W) < W σ at hW
    have h0 : 0 ≤ t - σ := sub_nonneg.2 ht.1
    have h1 := le_processRunningMax_of_mem_Icc (hcont (advance σ W)) (t := (t-σ).toNNReal) (T := T)
      ⟨zero_le, Real.toNNReal_le_toNNReal (by linarith [ht.2])⟩
    have e : fall (t-σ).toNNReal (advance σ W) = -(W t - W σ) := by
      simp [fall, advance, Real.coe_toNNReal _ h0, max_eq_left h0]
    rw [e] at h1
    linarith
  have hC : MeasurableSet {p : ℝ × ℝ | |p.2| < p.1} := measurableSet_lt (by fun_prop) measurable_fst
  have hq0 : 0 < σ/τ := by positivity
  have hq1 : σ/τ < 1 := (div_lt_one hτ0).2 hτ
  have g (v : ℝ) (hv : 0 ≤ v) : gaussianReal 0 v.toNNReal = (gaussianReal 0 1).map fun x => √v*x := by
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1
    exact NNReal.eq (by simp [Real.sq_sqrt hv, hv])
  have ha1 : arcsin √(σ/τ) < π := (arcsin_le_pi_div_two _).trans_lt (by linarith [pi_pos])
  calc _ ≤ ((gaussianReal 0 1).prod (gaussianReal 0 1))
          {q | cos (arcsin √(σ/τ)) * |q.2| < sin (arcsin √(σ/τ)) * q.1} :=
        cone_ge (arcsin_pos.2 (Real.sqrt_pos.2 hq0)) ha1
    _ = ((gaussianReal 0 σ.toNNReal).prod (gaussianReal 0 T)) {p | |p.2| < p.1} := by
        rw [g σ hσ.le, g (τ-σ) hT.le, Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
          Measure.map_apply (by fun_prop) hC]
        congr 1
        ext ⟨x, y⟩
        have e1 : sin (arcsin √(σ/τ)) = √σ/√τ := by
          rw [sin_arcsin (by linarith [Real.sqrt_nonneg (σ/τ)]) (Real.sqrt_le_one.2 hq1.le),
            Real.sqrt_div hσ.le]
        have e2 : cos (arcsin √(σ/τ)) = √(τ-σ)/√τ := by
          rw [cos_arcsin, Real.sq_sqrt hq0.le, ← Real.sqrt_div hT.le]
          congr 1; field_simp
        have hs := Real.sqrt_pos.2 hτ0
        simp only [mem_preimage, Prod.map_apply, mem_ofPred_eq, e1, e2, abs_mul,
          abs_of_nonneg (Real.sqrt_nonneg _)]
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_lt_div_iff_of_pos_right hs]
    _ = ((gaussianReal 0 σ.toNNReal).prod wiener) {p | processRunningMax fall T p.2 < p.1} := by
        rw [Measure.prod_apply hE, Measure.prod_apply hC]
        refine lintegral_congr fun x => ?_
        have h1 := hr.measure_mem_eq (measurableSet_Iio (a := x))
        have h2 := (hF.hasLaw_eval T).measure_eq (p := fun y => |y| < x)
          (measurableSet_lt (by fun_prop) measurable_const)
        exact (h1.trans h2).symm
    _ = wiener ((fun W : Path => (W σ, advance σ W)) ⁻¹'
          {p | processRunningMax fall T p.2 < p.1}) := by
        rw [← (past_future hσ.le).map_eq, Measure.map_apply_of_aemeasurable
          (past_future hσ.le).aemeasurable hE]
    _ ≤ _ := measure_mono hsub

theorem wiener_zero : ∀ᵐ W : Path ∂wiener, W 0 = 0 := by
  have h := (wiener_brownian.toIsPreBrownianReal.hasLaw_eval 0)
  rw [gaussianReal_zero_var] at h
  have := h.ae_iff (p := fun x => x = 0)
    (measurableSet_setOfPred.mp (measurableSet_singleton 0))
  simpa using this.mpr (by simp)

/-- Minus the path, from time 0 on. -/
def flip (W : Path) : Path := ⟨fun t => -(W (max t 0) - W 0), by fun_prop⟩

theorem flip_meas : Measurable flip := by
  refine ContinuousMap.measurable_iff_eval.mpr fun t => ?_
  simp only [flip, ContinuousMap.coe_mk]; fun_prop

theorem flip_map : wiener.map flip = wiener := by
  refine Eq.trans (Measure.map_congr ?_)
    (Penalised.Local.scaledPath_map wiener_brownian.neg le_rfl zero_lt_one)
  filter_upwards with W
  have hc : Continuous (fun t =>
      Penalised.Local.clock (-(fun s : ℝ≥0 => fun X : Path => X s)) 0 1 t W) := by
    unfold Penalised.Local.clock
    simp only [Pi.neg_apply]
    fun_prop
  ext t
  rw [Penalised.Local.scaledPath, dite_eq_left hc]
  simp [Penalised.Local.clock, flip, Real.coe_toNNReal']
  ring

theorem sign_meas (K : Set ℝ) (hK : IsCompact K) : MeasurableSet {W : Path | ∀ t ∈ K, 0 < W t} :=
  (ContinuousMap.isOpen_setOfPred_mapsTo hK isOpen_Ioi).measurableSet

/-- **Brownian motion has no zero on [σ,τ] with probability 2·arcsin(√(σ/τ))/π.** -/
theorem no_zero (hσ : 0 < σ) (hτ : σ < τ) :
    wiener {W : Path | ∀ t ∈ Icc σ τ, W t ≠ 0} = ENNReal.ofReal (2*arcsin √(σ/τ)/π) := by
  have hpos : wiener {W : Path | ∀ t ∈ Icc σ τ, 0 < W t} = ENNReal.ofReal (arcsin √(σ/τ)/π) :=
    le_antisymm ((measure_mono (show {W : Path | ∀ t ∈ Icc σ τ, 0 < W t} ⊆ {W | ∀ t ∈ Icc σ τ, 0 ≤ W t} from
      fun W h t ht => (h t ht).le)).trans (BrownianRange.stay hσ hτ))
      (stay_ge hσ hτ)
  have hm := sign_meas (Icc σ τ) isCompact_Icc
  have hneg : wiener {W : Path | ∀ t ∈ Icc σ τ, W t < 0} = ENNReal.ofReal (arcsin √(σ/τ)/π) := by
    rw [← hpos]
    conv_rhs => rw [← flip_map, Measure.map_apply flip_meas hm]
    refine measure_congr ?_
    filter_upwards [wiener_zero] with W h0
    refine forall₂_congr fun t ht => ?_
    have : max t 0 = t := max_eq_left (hσ.le.trans ht.1)
    simp [flip, this, h0]
  have hu : {W : Path | ∀ t ∈ Icc σ τ, W t ≠ 0} =
      {W | ∀ t ∈ Icc σ τ, W t < 0} ∪ {W | ∀ t ∈ Icc σ τ, 0 < W t} := by
    ext W
    refine ⟨fun h => ?_, fun h t ht => h.elim (fun h => (h t ht).ne) fun h => (h t ht).ne'⟩
    by_contra hne
    simp only [mem_union, mem_ofPred_eq, not_or, not_forall, not_lt] at hne
    obtain ⟨⟨u, hu, h1⟩, v, hv, h2⟩ := hne
    obtain ⟨z, hz, h3⟩ := isPreconnected_Icc.intermediate_value hv hu W.continuous.continuousOn ⟨h2, h1⟩
    exact h z hz h3
  rw [hu, measure_union _ hm, hneg, hpos, ← ENNReal.ofReal_add]
  · congr 1; ring
  · exact div_nonneg (arcsin_nonneg.2 (Real.sqrt_nonneg _)) pi_pos.le
  · exact div_nonneg (arcsin_nonneg.2 (Real.sqrt_nonneg _)) pi_pos.le
  · rw [Set.disjoint_left]
    intro W h1 h2
    have hs : σ ∈ Icc σ τ := ⟨le_rfl, hτ.le⟩
    exact lt_asymm (h1 σ hs) (h2 σ hs)

end OracleCount.WeakTrend
