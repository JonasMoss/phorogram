module

public import GridPilot.Main

/-! # The usual way to check the hypothesis

If p is absolutely continuous and ∫|p' - f'| tends to zero in probability, the slope of p is
consistent in the sense of `SlopeConsistent`. -/

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.GridPilot
open GeneralPilot
variable {f e : ℝ → ℝ} {p : ∀ n : ℕ, (Fin n → ℝ) → ℝ → ℝ}

/-- The total variation is at most ∫|e'|. -/
theorem variation_le (he : AbsolutelyContinuousOnInterval e 0 1) :
    eVariationOn e (Icc 0 1) ≤ ENNReal.ofReal (∫ x in (0:ℝ)..1, |deriv e x|) := by
  have hi : IntervalIntegrable (fun x => |deriv e x|) volume 0 1 := he.intervalIntegrable_deriv.abs
  have hs {y z : ℝ} (hy : y ∈ Icc (0:ℝ) 1) (hz : z ∈ Icc (0:ℝ) 1) : uIcc y z ⊆ uIcc 0 1 := by
    rw [uIcc_of_le zero_le_one]; exact uIcc_subset_Icc hy hz
  have h0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  let v (y : ℝ) : ℝ := ∫ x in (0:ℝ)..y, |deriv e x|
  have hle {y z : ℝ} (hy : y ∈ Icc (0:ℝ) 1) (hz : z ∈ Icc (0:ℝ) 1) (hyz : y ≤ z) :
      |e z - e y| ≤ v z - v y := by
    have h1 : v z - v y = ∫ x in y..z, |deriv e x| :=
      intervalIntegral.integral_interval_sub_left (hi.mono_set (hs h0 hz)) (hi.mono_set (hs h0 hy))
    rw [h1, ← (he.mono (hs hy hz)).integral_deriv_eq_sub]
    exact intervalIntegral.abs_integral_le_integral_abs hyz
  have hv : MonotoneOn v (Icc 0 1) := fun y hy z hz hyz =>
    sub_nonneg.1 ((abs_nonneg _).trans (hle hy hz hyz))
  refine (iSup_le fun ⟨N, u, hu, hmem⟩ => ?_ : eVariationOn e (Icc 0 1) ≤ eVariationOn v (Icc 0 1)
    ).trans ?_
  · refine (Finset.sum_le_sum fun i _ => ?_).trans (eVariationOn.sum_le (f := v) (n := N) hu hmem)
    rw [edist_dist, edist_dist, Real.dist_eq, Real.dist_eq]
    refine ENNReal.ofReal_le_ofReal ((hle (hmem i) (hmem (i+1)) (hu (Nat.le_succ i))).trans
      (le_abs_self _))
  · have h1 := hv.eVariationOn_eq h0 (⟨zero_le_one, le_rfl⟩ : (1:ℝ) ∈ Icc (0:ℝ) 1)
    rw [inter_self] at h1
    simpa only [v, intervalIntegral.integral_same, sub_zero] using h1.le

/-- **∫|p' - f'| → 0 in probability is enough.** -/
theorem slopeConsistent_of_integral (hf : AbsolutelyContinuousOnInterval f 0 1)
    (hp : ∀ n X, AbsolutelyContinuousOnInterval (p n X) 0 1)
    (h : ∀ ε > 0, Tendsto (fun n => sampleLaw f n
      {X | ε < ∫ x in (0:ℝ)..1, |deriv (p n X) x - deriv f x|}) atTop (𝓝 0)) :
    SlopeConsistent f p := by
  refine ⟨fun n X => by
    have := (hp n X).continuousOn
    rwa [uIcc_of_le zero_le_one] at this, fun ε hε => ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h ε hε)
    (fun _ => zero_le) fun n => measure_mono fun X hX => ?_
  have h0 : ENNReal.ofReal ε < eVariationOn (fun y => p n X y - f y) (Icc 0 1) := hX
  have h1 := h0.trans_le (variation_le ((hp n X).fun_sub hf))
  have h2 := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hε.le).1 h1
  refine h2.trans_eq (intervalIntegral.integral_congr_ae ?_)
  filter_upwards [(hp n X).ae_differentiableAt, hf.ae_differentiableAt] with x h3 h4 hx
  have hx' := uIoc_subset_uIcc hx
  rw [deriv_fun_sub (h3 hx') (h4 hx')]

end OracleCount.GridPilot
