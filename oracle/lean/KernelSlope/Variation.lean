module

public import GeneralPilot.Slopes
public import Mathlib.Topology.EMetricSpace.BoundedVariation

/-! # A consistent slope gives small total variation

`variation_le`: the total variation of an absolutely continuous function on [0,1] is at most the
integral of |e'|. `variation_small`: if the slope of the pilot is consistent in probability, the total
variation of the error of the pilot tends to zero in probability. `prob_of_mean` is Markov's
inequality for the slope. All of this holds for any pilot. -/

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.KernelSlope
open GeneralPilot
variable {e f g : ℝ → ℝ}

/-- **Total variation.** For e absolutely continuous on [0,1] it is at most ∫₀¹ |e'|. -/
theorem variation_le (he : AbsolutelyContinuousOnInterval e 0 1) :
    eVariationOn e (Icc 0 1) ≤ ENNReal.ofReal (∫ x in (0:ℝ)..1, |deriv e x|) := by
  have hi := he.intervalIntegrable_deriv.abs
  have hsub {a c : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (hc : c ∈ Icc (0:ℝ) 1) : uIcc a c ⊆ uIcc 0 1 := by
    rw [uIcc_of_le (zero_le_one (α := ℝ))]; exact uIcc_subset_Icc ha hc
  refine iSup_le fun ⟨N, u, hu, hmem⟩ => ?_
  have h1 (i : ℕ) : edist (e (u (i+1))) (e (u i)) ≤
      ENNReal.ofReal (∫ x in (u i)..(u (i+1)), |deriv e x|) := by
    rw [edist_dist, Real.dist_eq, ← (he.mono (hsub (hmem i) (hmem (i+1)))).integral_deriv_eq_sub]
    exact ENNReal.ofReal_le_ofReal (intervalIntegral.abs_integral_le_integral_abs (hu (Nat.le_succ i)))
  have h0 (i : ℕ) : 0 ≤ ∫ x in (u i)..(u (i+1)), |deriv e x| :=
    intervalIntegral.integral_nonneg (hu (Nat.le_succ i)) fun x _ => abs_nonneg _
  refine (Finset.sum_le_sum fun i _ => h1 i).trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => h0 i,
    intervalIntegral.sum_integral_adjacent_intervals fun i _ =>
      hi.mono_set (hsub (hmem i) (hmem (i+1)))]
  refine ENNReal.ofReal_le_ofReal ?_
  exact intervalIntegral.integral_mono_interval (hmem 0).1 (hu (Nat.zero_le N)) (hmem N).2
    (ae_of_all _ fun x => abs_nonneg _) hi

/-- The variation of the error is at most the L² distance of the slopes. -/
theorem variation_sub_le (hg : AbsolutelyContinuousOnInterval g 0 1)
    (hf : AbsolutelyContinuousOnInterval f 0 1) (hg2 : MemLp (deriv g) 2 unitVol)
    (hf2 : MemLp (deriv f) 2 unitVol) :
    eVariationOn (fun y => g y - f y) (Icc 0 1) ≤ ENNReal.ofReal √(sqDist (deriv g) (deriv f)) := by
  refine (variation_le (hg.fun_sub hf)).trans (ENNReal.ofReal_le_ofReal (Real.le_sqrt_of_sq_le ?_))
  have hae : ∀ᵐ x, x ∈ uIoc (0:ℝ) 1 →
      |deriv (fun y => g y - f y) x| = |deriv g x - deriv f x| := by
    filter_upwards [hg.ae_differentiableAt, hf.ae_differentiableAt] with x h1 h2 hx
    rw [deriv_fun_sub (h1 (uIoc_subset_uIcc hx)) (h2 (uIoc_subset_uIcc hx))]
  rw [intervalIntegral.integral_congr_ae hae]
  have h3 := hg2.sub hf2
  have h4 : IntervalIntegrable (fun x => (deriv g x - deriv f x) ^ 2) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact h3.integrable_sq
  have h5 : IntervalIntegrable (fun x => |deriv g x - deriv f x|) volume 0 1 :=
    (hg.intervalIntegrable_deriv.sub hf.intervalIntegrable_deriv).abs
  refine (sq_integral_unit_le h5 (by simpa only [sq_abs] using h4)).trans_eq ?_
  simp only [sq_abs]; rfl

/-- **From the slope to the variation, in probability.** -/
theorem variation_small (h : H1Density f) {p : ∀ n : ℕ, (Fin n → ℝ) → ℝ → ℝ}
    (hac : ∀ n X, AbsolutelyContinuousOnInterval (p n X) 0 1)
    (hsq : ∀ n X, MemLp (deriv (p n X)) 2 unitVol)
    (hp : ∀ η : ℝ, 0 < η → Tendsto (fun n =>
      sampleLaw f n {X | η < sqDist (deriv (p n X)) (deriv f)}) atTop (𝓝 0)) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n => sampleLaw f n
      {X | ENNReal.ofReal η < eVariationOn (fun y => p n X y - f y) (Icc 0 1)}) atTop (𝓝 0) := by
  have hf2 : MemLp (deriv f) 2 unitVol :=
    (memLp_two_iff_integrable_sq (measurable_deriv f).aestronglyMeasurable).mpr
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp h.sq)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hp (η ^ 2) (by positivity))
    (fun _ => zero_le) fun n => measure_mono fun X hX => ?_
  have h1 : ENNReal.ofReal η < _ := lt_of_lt_of_le hX (variation_sub_le (hac n X) h.ac (hsq n X) hf2)
  exact (Real.lt_sqrt hη.le).1 ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hη.le).1 h1)

/-- Markov's inequality for the slope. -/
theorem prob_of_mean {s : ∀ n : ℕ, (Fin n → ℝ) → ℝ → ℝ}
    (hi : ∀ᶠ n in atTop, Integrable (fun X => sqDist (s n X) (deriv f)) (sampleLaw f n))
    (hl : Tendsto (fun n => ∫ X, sqDist (s n X) (deriv f) ∂sampleLaw f n) atTop (𝓝 0))
    {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n => sampleLaw f n {X | η < sqDist (s n X) (deriv f)}) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n => ENNReal.ofReal (∫ X, sqDist (s n X) (deriv f) ∂sampleLaw f n) /
      ENNReal.ofReal η) atTop (𝓝 0) := by
    have := ENNReal.Tendsto.div_const (ENNReal.tendsto_ofReal hl) (b := ENNReal.ofReal η)
      (.inr (ENNReal.ofReal_pos.2 hη).ne')
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hi] with n hn
  rw [ofReal_integral_eq_lintegral_ofReal hn (ae_of_all _ fun X => sqDist_nonneg _ _)]
  have h2 : {X | η < sqDist (s n X) (deriv f)} ⊆
      {X | ENNReal.ofReal η ≤ ENNReal.ofReal (sqDist (s n X) (deriv f))} :=
    fun X hX => ENNReal.ofReal_le_ofReal (le_of_lt hX)
  exact (measure_mono h2).trans (meas_ge_le_lintegral_div
    hn.aemeasurable.ennreal_ofReal (ENNReal.ofReal_pos.2 hη).ne' ENNReal.ofReal_ne_top)

end OracleCount.KernelSlope
