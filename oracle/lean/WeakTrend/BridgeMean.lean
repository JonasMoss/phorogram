module

public import WeakTrend.BridgeLaw
public import WeakTrend.ShapeRatio
import Mathlib.Tactic

/-! # The oracle splits [0,1] at the zeros of a Brownian bridge

* `bridge_loss`: the limit D(h) of the risk is the mean loss of the function that has on each
  interval between two zeros of a Brownian bridge the mean of h there.
* `gaps_bridge`: the bin of the histogram in `cross_oracle` that contains a uniform random point
  converges in law to the interval between the two zeros of the bridge around such a point. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
noncomputable section
@[expose] public section
namespace OracleCount.WeakTrend

open Penalised.Local (Path wiener wiener_brownian)
open GeneralPilot

variable {b : ℕ → ℝ} {K : ℝ} {h : ℝ → ℝ} {W : Path} {s t x : ℝ}

/-- The covariance s(1-t) of a Brownian bridge. -/
theorem bridge_cov (hs : 0 ≤ s) (hst : s ≤ t) (ht : t < 1) :
    cov[fun W => bridge W s, fun W => bridge W t; wiener] = s*(1-t) := by
  have h1s : 0 < 1-s := by linarith
  have h1t : 0 < 1-t := by linarith
  have a1 : 0 ≤ s/(1-s) := by positivity
  have a2 : 0 ≤ t/(1-t) := div_nonneg (hs.trans hst) h1t.le
  have h2 : s/(1-s) ≤ t/(1-t) := by rw [div_le_div_iff₀ h1s h1t]; linarith
  have h3 : cov[fun W : Path => W (s/(1-s)), fun W => W (t/(1-t)); wiener] = s/(1-s) := by
    have h1 := wiener_brownian.toIsPreBrownianReal.covariance_eval (s/(1-s)).toNNReal
      (t/(1-t)).toNNReal
    rwa [min_eq_left (Real.toNNReal_le_toNNReal h2), Real.coe_toNNReal _ a1,
      Real.coe_toNNReal _ a2] at h1
  unfold bridge
  rw [covariance_const_mul_left, covariance_const_mul_right]
  rw [h3]; field_simp

/-- The points x and (s,t) with 0 < s < x < t < 1. -/
def inside : Set (ℝ × (ℝ × ℝ)) := {q | 0 < q.2.1 ∧ q.2.1 < q.1 ∧ q.1 < q.2.2 ∧ q.2.2 < 1}

/-- The points x and (s,t) with 0 ≤ s ≤ x ≤ t ≤ 1 and s < t. -/
def around : Set (ℝ × (ℝ × ℝ)) :=
  {q | 0 ≤ q.2.1 ∧ q.2.1 ≤ q.1 ∧ q.1 ≤ q.2.2 ∧ q.2.1 < q.2.2 ∧ q.2.2 ≤ 1}

theorem inside_meas : MeasurableSet inside := by
  have m1 : Measurable fun q : ℝ × (ℝ × ℝ) => q.2.1 := measurable_fst.comp measurable_snd
  have m2 : Measurable fun q : ℝ × (ℝ × ℝ) => q.2.2 := measurable_snd.comp measurable_snd
  exact (measurableSet_lt measurable_const m1).inter ((measurableSet_lt m1 measurable_fst).inter
    ((measurableSet_lt measurable_fst m2).inter (measurableSet_lt m2 measurable_const)))

theorem around_meas : MeasurableSet around := by
  have m1 : Measurable fun q : ℝ × (ℝ × ℝ) => q.2.1 := measurable_fst.comp measurable_snd
  have m2 : Measurable fun q : ℝ × (ℝ × ℝ) => q.2.2 := measurable_snd.comp measurable_snd
  exact (measurableSet_le measurable_const m1).inter ((measurableSet_le m1 measurable_fst).inter
    ((measurableSet_le measurable_fst m2).inter ((measurableSet_lt m1 m2).inter
      (measurableSet_le m2 measurable_const))))

/-- The mean over the zeros around a uniform random point. -/
theorem bridge_lint {Φ : ℝ → ℝ × ℝ → ℝ≥0∞} (hΦ : Measurable (Function.uncurry Φ)) :
    ∫⁻ W, (∫⁻ x in Ioo (0:ℝ) 1, Φ x (zerosAt x W)) ∂wiener =
      ∫⁻ p in pairs,
        ENNReal.ofReal (inten p.1 p.2) * ∫⁻ x in Ioo p.1 p.2, Φ x p := by
  have hm := pairs_meas
  have hi := inten_meas.ennreal_ofReal
  -- first the paths, then the point
  have e1 : ∀ W : Path, ∫⁻ x in Ioo (0:ℝ) 1, Φ x (zerosAt x W) = ∫⁻ x in Ioo (0:ℝ) 1, Φ x
      (if x ∈ Ioo (0:ℝ) 1 then lastZero W x else 0, if x ∈ Ioo (0:ℝ) 1 then nextZero W x else 1) :=
    fun W => setLIntegral_congr_fun measurableSet_Ioo fun x hx => by
      simp only [ite_eq_left hx]; rfl
  simp only [e1]
  have hm2 : Measurable (Function.uncurry fun (W : Path) (x : ℝ) => Φ x
      (if x ∈ Ioo (0:ℝ) 1 then lastZero W x else 0, if x ∈ Ioo (0:ℝ) 1 then nextZero W x else 1)) :=
    hΦ.comp (measurable_snd.prodMk (lastZero_meas.prodMk nextZero_meas))
  rw [lintegral_lintegral_swap hm2.aemeasurable]
  have e2 : ∀ x ∈ Ioo (0:ℝ) 1, ∫⁻ W, Φ x (if x ∈ Ioo (0:ℝ) 1 then lastZero W x else 0,
      if x ∈ Ioo (0:ℝ) 1 then nextZero W x else 1) ∂wiener =
      ∫⁻ p, (Ioo 0 x ×ˢ Ioo x 1).indicator (fun p => ENNReal.ofReal (inten p.1 p.2) * Φ x p) p := by
    intro x hx
    simp only [ite_eq_left hx]
    have hΦx : Measurable (Φ x) := hΦ.comp (measurable_const.prodMk measurable_id)
    have h1 := lintegral_map (μ := wiener) hΦx (zerosAt_meas hx)
    rw [zeros_law hx, lintegral_withDensity_eq_lintegral_mul _ hi hΦx] at h1
    rw [lintegral_indicator (measurableSet_Ioo.prod measurableSet_Ioo)]
    exact h1.symm
  rw [setLIntegral_congr_fun measurableSet_Ioo e2, ← lintegral_indicator measurableSet_Ioo]
  -- then the zeros before the point
  let F (x : ℝ) (p : ℝ × ℝ) : ℝ≥0∞ :=
    inside.indicator (fun q => ENNReal.ofReal (inten q.2.1 q.2.2) * Φ q.1 q.2) (x, p)
  have hF : Measurable (Function.uncurry F) :=
    Measurable.indicator ((hi.comp measurable_snd).mul hΦ) inside_meas
  have F1 {x : ℝ} {p : ℝ × ℝ} (h : (x,p) ∈ inside) :
      F x p = ENNReal.ofReal (inten p.1 p.2) * Φ x p := indicator_of_mem h _
  have F0 {x : ℝ} {p : ℝ × ℝ} (h : (x,p) ∉ inside) : F x p = 0 := indicator_of_notMem h _
  have e3 : ∀ x, (Ioo (0:ℝ) 1).indicator (fun x => ∫⁻ p, (Ioo 0 x ×ˢ Ioo x 1).indicator
      (fun p => ENNReal.ofReal (inten p.1 p.2) * Φ x p) p) x = ∫⁻ p, F x p := by
    intro x
    by_cases hx : x ∈ Ioo (0:ℝ) 1
    · rw [indicator_of_mem hx]
      refine lintegral_congr fun p => ?_
      by_cases hp : p ∈ Ioo 0 x ×ˢ Ioo x 1
      · rw [indicator_of_mem hp, F1 ⟨hp.1.1, hp.1.2, hp.2.1, hp.2.2⟩]
      · rw [indicator_of_notMem hp, F0 fun h => hp ⟨⟨h.1, h.2.1⟩, h.2.2.1, h.2.2.2⟩]
    · rw [indicator_of_notMem hx, lintegral_congr fun p => F0 (x := x) (p := p)
        fun h => hx ⟨h.1.trans h.2.1, h.2.2.1.trans h.2.2.2⟩, lintegral_zero]
  simp only [e3]
  rw [lintegral_lintegral_swap hF.aemeasurable, ← lintegral_indicator hm]
  refine lintegral_congr fun p => ?_
  by_cases hp : p ∈ pairs
  · rw [indicator_of_mem hp, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_indicator measurableSet_Ioo]
    refine lintegral_congr fun x => ?_
    by_cases hx : x ∈ Ioo p.1 p.2
    · rw [indicator_of_mem hx, F1 ⟨hp.1, hx.1, hx.2, hp.2.2⟩]
    · rw [indicator_of_notMem hx, F0 fun h => hx ⟨h.2.1, h.2.2.1⟩]
  · rw [indicator_of_notMem hp, lintegral_congr fun x => F0 (x := x) (p := p)
      fun h => hp ⟨h.1, h.2.1.trans h.2.2.1, h.2.2.2⟩, lintegral_zero]

/-- The same for a bounded function with real values. -/
theorem bridge_int {φ : ℝ → ℝ × ℝ → ℝ} (hφ : Measurable (Function.uncurry φ)) {C : ℝ}
    (h0 : ∀ x p, 0 ≤ φ x p) (hC : ∀ x p, φ x p ≤ C) :
    ∫ W, (∫ x in (0:ℝ)..1, φ x (zerosAt x W)) ∂wiener =
      (∫⁻ p in pairs, ENNReal.ofReal (inten p.1 p.2) *
        ∫⁻ x in Ioo p.1 p.2, ENNReal.ofReal (φ x p)).toReal := by
  have hm2 : Measurable (Function.uncurry fun (W : Path) (x : ℝ) => φ x
      (if x ∈ Ioo (0:ℝ) 1 then lastZero W x else 0, if x ∈ Ioo (0:ℝ) 1 then nextZero W x else 1)) :=
    hφ.comp (measurable_snd.prodMk (lastZero_meas.prodMk nextZero_meas))
  have e1 : ∀ W : Path, ∫ x in (0:ℝ)..1, φ x (zerosAt x W) = ∫ x in Ioo (0:ℝ) 1, φ x
      (if x ∈ Ioo (0:ℝ) 1 then lastZero W x else 0, if x ∈ Ioo (0:ℝ) 1 then nextZero W x else 1) := by
    intro W
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo fun x hx => by simp only [ite_eq_left hx]; rfl
  simp only [e1]
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun W => integral_nonneg fun x => h0 _ _)
    (hm2.stronglyMeasurable.integral_prod_right).aestronglyMeasurable,
    ← bridge_lint (Φ := fun x p => ENNReal.ofReal (φ x p)) hφ.ennreal_ofReal]
  congr 1
  refine lintegral_congr fun W => ?_
  rw [ofReal_integral_eq_lintegral_ofReal ?_ (ae_of_all _ fun x => h0 _ _)]
  · exact setLIntegral_congr_fun measurableSet_Ioo fun x hx => by simp only [ite_eq_left hx]; rfl
  · refine Integrable.of_bound (hm2.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      C (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (h0 _ _)]; exact hC _ _

theorem inten_split (s t : ℝ) :
    1/(t-s) * (1/(2*Real.pi*√(s*(t-s)*(1-t)))) = inten s t := by
  rw [inten, div_mul_div_comm, one_mul, mul_comm (t-s)]

theorem avg_meas (hh : Continuous h) : Measurable fun p : ℝ × ℝ => avg h p.1 p.2 := by
  have h1 := (prim_cont hh).measurable
  have e : (fun p : ℝ × ℝ => avg h p.1 p.2) =
      fun p => ((∫ x in (0:ℝ)..p.2, h x) - ∫ x in (0:ℝ)..p.1, h x)/(p.2-p.1) := by
    funext p
    rw [avg, intervalIntegral.integral_interval_sub_left (hh.intervalIntegrable _ _)
      (hh.intervalIntegrable _ _)]
  rw [e]
  exact ((h1.comp measurable_snd).sub (h1.comp measurable_fst)).div
    (measurable_snd.sub measurable_fst)

/-- **D(h) is the mean loss between the zeros of a Brownian bridge.** The function that has on each
interval between two zeros the mean of h there differs from h by D(h) in mean squared distance. -/
theorem bridge_loss (hh : Shape K h) :
    ∫ W, (∫ x in (0:ℝ)..1, (h x - avg h (lastZero W x) (nextZero W x))^2) ∂wiener = zeroLoss h := by
  have hc := hh.cont
  -- cut the integrand off where it plays no part
  let φ (x : ℝ) (p : ℝ × ℝ) : ℝ := around.indicator (fun q => (h q.1 - avg h q.2.1 q.2.2)^2) (x,p)
  have φ1 {x : ℝ} {p : ℝ × ℝ} (hq : (x,p) ∈ around) : φ x p = (h x - avg h p.1 p.2)^2 :=
    indicator_of_mem hq _
  have hφ : Measurable (Function.uncurry φ) := Measurable.indicator
    (((hc.measurable.comp measurable_fst).sub ((avg_meas hc).comp measurable_snd)).pow_const 2)
      around_meas
  have h0 : ∀ x p, 0 ≤ φ x p := fun x p => indicator_nonneg (fun _ _ => sq_nonneg _) _
  have hC : ∀ x p, φ x p ≤ (2*K)^2 := by
    intro x p
    by_cases hq : (x,p) ∈ around
    · rw [φ1 hq]
      obtain ⟨q1, q2, q3, q4, q5⟩ := hq
      simp only at q1 q2 q3 q4 q5
      have a1 := hh.bound (x := x) ⟨q1.trans q2, q3.trans q5⟩
      have a2 : |avg h p.1 p.2| ≤ K := by
        have := intervalIntegral.norm_integral_le_of_norm_le_const (a := p.1) (b := p.2) (f := h)
          (C := K) fun y hy => by
            rw [uIoc_of_le q4.le] at hy
            exact hh.bound ⟨q1.trans hy.1.le, hy.2.trans q5⟩
        have hl := sub_pos.mpr q4
        rw [Real.norm_eq_abs, abs_of_pos hl] at this
        rw [avg, abs_div, abs_of_pos hl, div_le_iff₀ hl]; exact this
      have a3 : |h x - avg h p.1 p.2| ≤ 2*K := (abs_sub _ _).trans (by linarith)
      exact sq_le_sq' (abs_le.mp a3).1 (abs_le.mp a3).2
    · have e : φ x p = 0 := indicator_of_notMem hq _
      rw [e]; positivity
  have key := bridge_int hφ h0 hC
  have e1 : ∀ᵐ W : Path ∂wiener, ∫ x in (0:ℝ)..1, φ x (zerosAt x W) =
      ∫ x in (0:ℝ)..1, (h x - avg h (lastZero W x) (nextZero W x))^2 := by
    -- almost no x is a zero
    have hz : ∀ x ∈ Ioo (0:ℝ) 1, ∀ᵐ W ∂wiener, lastZero W x < nextZero W x := by
      intro x hx
      have h1 : ∀ᵐ p ∂(wiener.map (zerosAt x)), p.1 < p.2 := by
        rw [zeros_law hx]
        refine (withDensity_absolutelyContinuous _ _).ae_le ?_
        filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with p hp
        exact hp.1.2.trans hp.2.1
      exact ae_of_ae_map (zerosAt_meas hx).aemeasurable h1
    have hm : MeasurableSet {q : Path × ℝ | (if q.2 ∈ Ioo (0:ℝ) 1 then lastZero q.1 q.2 else 0) <
        if q.2 ∈ Ioo (0:ℝ) 1 then nextZero q.1 q.2 else 1} :=
      measurableSet_lt lastZero_meas nextZero_meas
    have h2 : ∀ᵐ x ∂(volume : Measure ℝ), ∀ᵐ W : Path ∂wiener,
        (if x ∈ Ioo (0:ℝ) 1 then lastZero W x else 0) <
          if x ∈ Ioo (0:ℝ) 1 then nextZero W x else 1 := ae_of_all _ fun x => by
      by_cases hx : x ∈ Ioo (0:ℝ) 1
      · simp only [ite_eq_left hx]; exact hz x hx
      · simp only [ite_eq_right hx, zero_lt_one, eventually_true]
    filter_upwards [(Measure.ae_ae_comm (p := fun (W : Path) (x : ℝ) =>
      (if x ∈ Ioo (0:ℝ) 1 then lastZero W x else 0) <
        if x ∈ Ioo (0:ℝ) 1 then nextZero W x else 1) hm).mpr h2] with W hW
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hW, (measure_singleton (1:ℝ) : volume {(1:ℝ)} = 0) |> compl_mem_ae_iff.mpr] with
      x h3 h4 hx
    rw [uIoc_of_le zero_le_one] at hx
    have hx' : x ∈ Ioo (0:ℝ) 1 := ⟨hx.1, lt_of_le_of_ne hx.2 h4⟩
    simp only [ite_eq_left hx'] at h3
    have m1 := lastZero_mem (W := W) hx'.1.le
    have m2 := nextZero_mem (W := W) hx'.2.le
    exact φ1 (p := zerosAt x W) ⟨m1.1, m1.2, m2.1, h3, m2.2⟩
  rw [← integral_congr_ae e1, key, zeroLoss]
  have hm := pairs_meas
  have e2 : ∀ p ∈ pairs,
      spread h p.1 p.2/(p.2-p.1) * (1/(2*Real.pi*√(p.1*(p.2-p.1)*(1-p.2)))) =
        inten p.1 p.2 * spread h p.1 p.2 := fun p hp => by
    rw [← inten_split]; ring
  rw [setIntegral_congr_fun hm e2, integral_eq_lintegral_of_nonneg_ae]
  · congr 1
    refine setLIntegral_congr_fun hm fun p hp => ?_
    have hp1 := hp.2.1
    rw [ENNReal.ofReal_mul (inten_nonneg hp1.le)]
    congr 1
    rw [spread, intervalIntegral.integral_of_le hp1.le, integral_Ioc_eq_integral_Ioo,
      ofReal_integral_eq_lintegral_ofReal _ (ae_of_all _ fun _ => sq_nonneg _)]
    · refine setLIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
      simp only [φ1 (show (x,p) ∈ around from ⟨hp.1.le, hx.1.le, hx.2.le, hp1, hp.2.2.le⟩)]
    · exact ((show Continuous fun x => (h x - avg h p.1 p.2)^2 by fun_prop).integrableOn_Icc).mono_set
        Ioo_subset_Icc_self
  · filter_upwards [ae_restrict_mem hm] with p hp
    exact mul_nonneg (inten_nonneg hp.2.1.le) (spread_nonneg hp.2.1.le)
  · refine ((inten_meas.mul (((vari_meas hc).mul (measurable_snd.sub measurable_fst)))
      ).aestronglyMeasurable).congr ?_
    filter_upwards [ae_restrict_mem hm] with p hp
    have := (sub_pos.mpr hp.2.1).ne'
    simp only [Pi.mul_apply, Pi.sub_apply, vari_eq hc hp.2.1]
    field_simp

/-- The interval between two zeros of the bridge that contains a uniform random point. -/
theorem bridge_gap {ψ : ℝ → ℝ → ℝ} (hψ : Measurable (Function.uncurry ψ)) {C : ℝ}
    (h0 : ∀ s t, 0 ≤ ψ s t) (hC : ∀ s t, ψ s t ≤ C) :
    ∫ W, (∫ x in (0:ℝ)..1, ψ (lastZero W x) (nextZero W x)) ∂wiener =
      ∫ p, thirds p * ψ p.1 (p.1+p.2) := by
  have key := bridge_int (φ := fun _ p => ψ p.1 p.2) (hψ.comp measurable_snd)
    (fun _ _ => h0 _ _) (fun _ _ => hC _ _)
  simp only [zerosAt] at key
  rw [key, ← thirds_change hψ, integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ fun p => mul_nonneg (h0 _ _) (by positivity))
    (hψ.mul (by fun_prop)).aestronglyMeasurable]
  congr 1
  refine setLIntegral_congr_fun pairs_meas fun p hp => ?_
  have hp1 := sub_pos.mpr hp.2.1
  rw [setLIntegral_const, Real.volume_Ioo, ← ENNReal.ofReal_mul (h0 _ _),
    ← ENNReal.ofReal_mul (inten_nonneg hp.2.1.le), ← inten_split]
  congr 1
  field_simp

/-- **The cuts are the zeros of a Brownian bridge in the limit.** Take the bin of the histogram in
`cross_oracle` that contains an independent uniform point. It converges in law to the interval
between two zeros of a Brownian bridge that contains such a point. -/
theorem gaps_bridge (hh : Shape K h) (hb : Tendsto (fun n : ℕ => √(n:ℝ) * b n) atTop (𝓝 0))
    {ψ : ℝ → ℝ → ℝ} (hψ : Continuous (Function.uncurry ψ)) {C : ℝ}
    (h0 : ∀ s t, 0 ≤ ψ s t) (hC : ∀ s t, ψ s t ≤ C) :
    Tendsto (fun n : ℕ => if hn : 0 < n then
      ∫ X, ∑ e ∈ crossBins h (b n) hn X, (e.2-e.1)*ψ e.1 e.2 ∂sampleLaw (tilt h (b n)) n else 0) atTop
      (𝓝 (∫ W, (∫ x in (0:ℝ)..1, ψ (lastZero W x) (nextZero W x)) ∂wiener)) := by
  have hs := small_shape hb K
  have hC0 : 0 ≤ C := (h0 0 0).trans (hC 0 0)
  let g (n : ℕ) (s t : ℝ) : ℝ :=
    (qt h (b n) t - qt h (b n) s) * ψ (qt h (b n) s) (qt h (b n) t)
  let ψ' (n : ℕ) (s t : ℝ) : ℝ := if |b n| * K ≤ 1/2 then g n s t/(t-s) else 0
  have hev : ∀ᶠ n in atTop, |b n| * K ≤ 1/2 := hs.eventually_le_const (by norm_num)
  have key := gaps_tendsto (ψ := ψ') (ψ0 := ψ) (C := 2*C) (fun n s t h1 h2 h3 => by
      simp only [ψ']
      split_ifs with hc
      · have hb1 : |b n| * K < 1 := by linarith
        have ms : s ∈ Set.Icc (0:ℝ) 1 := ⟨h1, by linarith⟩
        have mt : t ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith, h3⟩
        have hq := qt_strict (b := b n) hh hb1 ms mt h2
        have hl := qt_len (b := b n) hh hb1 ms mt h2.le
        have hts := sub_pos.mpr h2
        have a2 : 1/2*(qt h (b n) t - qt h (b n) s) ≤ t - s :=
          le_trans (mul_le_mul_of_nonneg_right (by linarith) (sub_pos.mpr hq).le) hl
        rw [abs_of_nonneg (div_nonneg (mul_nonneg (sub_pos.mpr hq).le (h0 _ _)) hts.le),
          div_le_iff₀ hts]
        calc g n s t ≤ (2*(t-s))*C := mul_le_mul (by linarith) (hC _ _) (h0 _ _) (by linarith)
          _ = _ := by ring
      · simp; positivity) hψ.measurable (fun s t h1 h2 h3 a c ha hc => by
      have q1 := qt_tendsto hh hb ⟨h1, h2.trans h3⟩ ha
      have q2 := qt_tendsto hh hb ⟨h1.trans h2, h3⟩ hc
      have hts := (sub_pos.mpr h2).ne'
      have h4 := (((q2.sub q1).mul ((hψ.tendsto (s,t)).comp (q1.prodMk_nhds q2))).div (hc.sub ha) hts)
      rw [mul_div_cancel_left₀ _ hts] at h4
      refine h4.congr' ?_
      filter_upwards [hev] with n hn
      simp only [ψ', hn, ite_true]; rfl)
  rw [bridge_gap hψ.measurable h0 hC]
  refine key.congr' ?_
  filter_upwards [hev, eventually_gt_atTop 0] with n hn h1
  have hn0 : (0:ℝ) < n := by exact_mod_cast h1
  have hb1 : |b n| * K < 1 := by linarith
  let G (l : List ℕ) : ℝ := ∑ p ∈ spots n, ind (Cons p.2 p.1 l) *
    g n ((p.2:ℝ)/n) (((p.2+p.1:ℕ):ℝ)/n)
  have e : ∀ X, ∑ e ∈ crossBins h (b n) h1 X, (e.2-e.1)*ψ e.1 e.2 = G (ulst h (b n) h1 X) :=
    fun X => crossBins_sum hh hb1 h1 X fun e => (e.2-e.1)*ψ e.1 e.2
  simp only [dite_eq_left h1, e]
  rw [mean_ulst hh hb1 h1 G]
  simp only [G]
  rw [tot_gaps n (fun i L : ℕ => g n ((i:ℝ)/n) (((i+L:ℕ):ℝ)/n))]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hp := mem_spots.mp hp
  have hL : (0:ℝ) < p.1 := by exact_mod_cast hp.1
  simp only [ψ', hn, ite_true]
  have e : ((p.2+p.1:ℕ):ℝ)/n - (p.2:ℝ)/n = (p.1:ℝ)/n := by push_cast; ring
  rw [e]; field_simp

end OracleCount.WeakTrend
