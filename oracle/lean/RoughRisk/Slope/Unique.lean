module

public import RoughRisk.Interface

/-! # The mean square slope is unique and measurable

If f has the slope d at x, the second difference of its primitive at x, over r², goes to d. So the
slope is unique, it is the derivative where there is one, and it is measurable. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.RoughRisk
open GeneralPilot hiding bias
open SharpRisk FrequencyRule JumpRisk

variable {f u v : ℝ → ℝ} {M x d l r : ℝ}

/-- Cauchy and Schwarz on an interval. -/
theorem sq_int_le (h1 : IntervalIntegrable u volume l r)
    (h2 : IntervalIntegrable (fun x => u x ^ 2) volume l r) (h : l < r) :
    (∫ x in l..r, u x) ^ 2 ≤ (r - l) * ∫ x in l..r, u x ^ 2 := by
  have h3 := (int_sub_sq h1 h2 ((∫ x in l..r, u x)/(r-l))).2
  have h4 : 0 ≤ ∫ y in l..r, (u y - (∫ x in l..r, u x)/(r-l)) ^ 2 :=
    intervalIntegral.integral_nonneg_of_forall h.le fun _ => sq_nonneg _
  have h5 := sub_pos.mpr h
  rw [h3] at h4
  have h6 : (r-l) * ((∫ x in l..r, u x ^ 2) - 2*((∫ x in l..r, u x)/(r-l))*(∫ x in l..r, u x)
      + (r-l)*((∫ x in l..r, u x)/(r-l))^2) =
      (r - l) * (∫ x in l..r, u x ^ 2) - (∫ x in l..r, u x) ^ 2 := by field_simp; ring
  have := mul_nonneg h5.le h4
  linarith

/-- f minus a continuous function has an integrable square. -/
theorem sub_sq_ii (h : BDens f M) (hv : Continuous v) (a b : ℝ) :
    IntervalIntegrable (fun y => (f y - v y) ^ 2) volume a b := by
  have h1 : IntervalIntegrable (fun y => f y ^ 2) volume a b := by simpa using h.sq_int 0 a b
  have h2 := (h.int a b).mul_continuousOn (hv.const_mul 2).continuousOn
  have h3 := (h1.sub h2).add ((hv.pow 2).intervalIntegrable a b)
  refine h3.congr fun y _ => ?_
  change f y ^ 2 - f y * (2 * v y) + v y ^ 2 = (f y - v y) ^ 2
  ring

/-- The second difference of the primitive goes to the slope. -/
theorem SlopeAt.second (hs : SlopeAt f x d) (h : BDens f M) :
    Tendsto (fun r : ℝ => (prim f (x+r) + prim f (x-r) - 2 * prim f x) / r ^ 2) (𝓝[>] 0) (𝓝 d) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h0 : Tendsto (fun r : ℝ => √(4 * ((∫ y in (x-r)..(x+r), (f y - f x - d * (y-x)) ^ 2) / r ^ 3)))
      (𝓝[>] 0) (𝓝 0) := by
    simpa using (Tendsto.const_mul 4 hs).sqrt
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h0
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  rw [Real.norm_eq_abs]
  refine Real.abs_le_sqrt ?_
  have hv : Continuous fun y => f x + d * (y-x) := by fun_prop
  have e : ∀ y, f y - f x - d * (y-x) = f y - (f x + d * (y-x)) := fun y => by ring
  have hi (a b : ℝ) : IntervalIntegrable (fun y => (f y - f x - d * (y-x)) ^ 2) volume a b := by
    simpa only [e] using sub_sq_ii h hv a b
  have hj (a b : ℝ) : IntervalIntegrable (fun y => f y - f x - d * (y-x)) volume a b := by
    simpa only [e] using (h.int a b).sub (hv.intervalIntegrable a b)
  have hk (a b : ℝ) : ∫ y in a..b, (f y - f x - d * (y-x)) =
      prim f b - prim f a - (b-a) * f x - d * ((b-x)^2 - (a-x)^2)/2 := by
    simp only [e]
    rw [intervalIntegral.integral_sub (h.int a b) (hv.intervalIntegrable a b), h.prim_sub,
      intervalIntegral.integral_add intervalIntegrable_const
        (Continuous.intervalIntegrable (by fun_prop) a b), intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_sub_right (fun y => y) x,
      integral_id, smul_eq_mul]
    ring
  have h1 := sq_int_le (hj x (x+r)) (hi x (x+r)) (by linarith)
  have h2 := sq_int_le (hj (x-r) x) (hi (x-r) x) (by linarith)
  have h3 := intervalIntegral.integral_add_adjacent_intervals (hi (x-r) x) (hi x (x+r))
  rw [hk] at h1 h2
  rw [← h3]
  set A := ∫ y in (x-r)..x, (f y - f x - d * (y-x)) ^ 2
  set B := ∫ y in x..(x+r), (f y - f x - d * (y-x)) ^ 2
  have h4 : ((prim f (x+r) + prim f (x-r) - 2 * prim f x) / r^2 - d)^2 =
    (prim f (x+r) + prim f (x-r) - 2 * prim f x - d*r^2)^2 / r^4 := by field_simp
  have h5 : 4 * ((A + B)/r^3) = 4*(r*(A+B))/r^4 := by field_simp
  rw [h4, h5]
  gcongr
  nlinarith [sq_nonneg ((prim f (x+r) - prim f x - (x+r-x) * f x - d * ((x+r-x)^2 - (x-x)^2)/2) +
    (prim f x - prim f (x-r) - (x-(x-r)) * f x - d * ((x-x)^2 - (x-r-x)^2)/2)),
    (by linarith : x + r - x = r), (by linarith : x - (x - r) = r)]

/-- **The slope is unique.** -/
theorem SlopeAt.unique {d' : ℝ} (h1 : SlopeAt f x d) (h2 : SlopeAt f x d') (h : BDens f M) : d = d' :=
  tendsto_nhds_unique (h1.second h) (h2.second h)

theorem SlopeAt.slopeAt (hs : SlopeAt f x d) : SlopeAt f x (slope f x) := by
  have h : ∃ d, SlopeAt f x d := ⟨d, hs⟩
  rw [slope, dite_eq_left h]; exact h.choose_spec

theorem SlopeAt.slope_eq (hs : SlopeAt f x d) (h : BDens f M) : slope f x = d :=
  hs.slopeAt.unique hs h

/-- A function with a derivative has this slope in the mean square sense. -/
theorem slopeAt_of_hasDerivAt (h : HasDerivAt u d x) : SlopeAt u x d := by
  have h1 := hasDerivAt_iff_isLittleO.mp h
  rw [SlopeAt, Metric.tendsto_nhds]
  intro ε hε
  have hc : 0 < √(ε/4) := by positivity
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff.mp (h1.def hc)
  filter_upwards [Ioo_mem_nhdsGT hδ] with r hr
  have h2 : ‖∫ y in (x-r)..(x+r), (u y - u x - d * (y-x)) ^ 2‖ ≤ (ε/4 * r^2) * |x+r-(x-r)| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun y hy => ?_
    rw [uIoc_of_le (by linarith [hr.1])] at hy
    have h3 : |y - x| ≤ r := abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have h4 := hb (y := y) (by rw [Real.dist_eq]; exact h3.trans_lt hr.2)
    rw [smul_eq_mul, mul_comm (y-x) d, Real.norm_eq_abs, Real.norm_eq_abs] at h4
    rw [norm_pow, Real.norm_eq_abs]
    calc |u y - u x - d * (y-x)| ^ 2 ≤ (√(ε/4) * |y-x|)^2 := by gcongr
      _ = ε/4 * |y-x|^2 := by rw [mul_pow, Real.sq_sqrt (by positivity)]
      _ ≤ _ := by gcongr
  have hr0 := hr.1
  rw [dist_zero_right, norm_div, Real.norm_of_nonneg (by positivity : 0 ≤ r^3),
    div_lt_iff₀ (by positivity)]
  rw [show |x+r-(x-r)| = 2*r by rw [show x+r-(x-r) = 2*r by ring, abs_of_pos (by linarith)]] at h2
  have : 0 < ε * r^3 := by positivity
  nlinarith

/-- **Where f has a derivative, the slope is the derivative.** -/
theorem slope_eq_deriv (h : BDens f M) (hd : DifferentiableAt ℝ f x) : slope f x = deriv f x :=
  (slopeAt_of_hasDerivAt hd.hasDerivAt).slope_eq h

/-- The slope is measurable if it exists almost everywhere. -/
theorem slope_meas {μ : Measure ℝ} (h : BDens f M) (hs : ∀ᵐ x ∂μ, SlopeAt f x (slope f x)) :
    AEStronglyMeasurable (slope f) μ := by
  have h0 : Tendsto (fun n : ℕ => (1:ℝ)/((n:ℝ)+1)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun n => by simp only [mem_Ioi]; positivity⟩
  refine aestronglyMeasurable_of_tendsto_ae atTop (f := fun (n:ℕ) x => (prim f (x+1/((n:ℝ)+1)) +
    prim f (x-1/((n:ℝ)+1)) - 2 * prim f x) / (1/((n:ℝ)+1)) ^ 2) (fun n => ?_)
    (hs.mono fun x hx => (hx.second h).comp h0)
  have := h.cont
  exact (Continuous.aestronglyMeasurable (by fun_prop))

end OracleCount.RoughRisk
