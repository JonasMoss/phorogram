import LossWeight.Placed
import FixedPlaces.Best

/-! # The best places for bins fixed before the data, for a weighted loss

The limit for x n^(1/3) bins placed by r is `placedCostW v f r x`, by `placed_weighted`. Write
θ = (f'^2/f)^(1/3) and Θ = ∫ θ.

* `placedW_ge`, `placedW_eq_iff`: it is at least r_* ∫ v (f|f'|)^(2/3), with equality exactly when
  f'^2 = 6 f (x r)³. This condition does not contain v.
* `chi_placed`: for v = 1/f it is ∫ θ³/r² / (12x²) + x.
* `chi_places_ge`, `chi_places_eq_iff`: for a given x this is at least Θ³/(12x²) + x, with equality
  exactly when r = θ/Θ.
* `chi_theta_placed`: if θ is bounded below, the bins placed by θ/Θ attain it.
* `chi_places_near`: in general densities r bounded below come as close to it as one likes. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace OracleCount.LossWeight
open GeneralPilot SharpRisk GridGeneral FewKnots FixedPlaces EdgePlaces Information Budget

variable {v f r : ℝ → ℝ} {c x : ℝ}

theorem weight_int {g : ℝ → ℝ} (hv : ContinuousOn v (Icc 0 1)) (hg : Integrable g unitVol) :
    Integrable (fun y => v y * g y) unitVol :=
  ((show IntegrableOn g (Icc 0 1) volume from
    (integrableOn_Icc_iff_integrableOn_Ioc (by simp)).2 hg).continuousOn_mul hv isCompact_Icc).mono_set
      Ioc_subset_Icc_self

theorem unit_mem' : ∀ᵐ y ∂unitVol, y ∈ Icc (0:ℝ) 1 :=
  (ae_restrict_mem measurableSet_Ioc).mono fun _ h => Ioc_subset_Icc_self h

theorem placedCostW_integral (hv : ContinuousOn v (Icc 0 1)) (h : H1Density f) (hc : 0 < c)
    (hr : Placement r c) : placedCostW v f r x = ∫ y, v y * pointCost f r x y ∂unitVol := by
  have i1 := (weight_int hv (ratio_int h hc hr)).mul_const (1/12/x^2)
  have i2 := (weight_int hv (mass_int h hr)).const_mul x
  have e (y : ℝ) : v y * pointCost f r x y = v y * (deriv f y ^ 2 / r y ^ 2) * (1/12/x^2) +
      x * (v y * (f y * r y)) := by rw [pointCost_eq]; ring
  simp_rw [e]
  rw [integral_add i1 i2, integral_mul_const, integral_const_mul, placedCostW,
    intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one, unitVol]
  simp only [mul_assoc]
  ring

/-- The least value over all fixed bins, r_* ∫ v (f|f'|)^(2/3) with r_* = 3/(2·6^(1/3)). -/
def baselineW (v f : ℝ → ℝ) : ℝ :=
  classicalK * ∫ y in (0:ℝ)..1, v y * (f y * |deriv f y|)^(2/3:ℝ)

theorem baselineW_integral (v f : ℝ → ℝ) :
    baselineW v f = ∫ y, v y * target (deriv f y) (f y) ∂unitVol := by
  unfold baselineW target
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_const_mul, unitVol]
  exact integral_congr_ae (ae_of_all _ fun y => by simp only; ring)

theorem pointW_ge (hpos : ∀ y ∈ Icc (0:ℝ) 1, 0 < v y) (h : H1Density f) (hc : 0 < c)
    (hr : Placement r c) (hx : 0 < x) :
    ∀ᵐ y ∂unitVol, v y * target (deriv f y) (f y) ≤ v y * pointCost f r x y := by
  filter_upwards [point_ge h hc hr hx, unit_mem'] with y h1 h2
  exact mul_le_mul_of_nonneg_left h1 (hpos y h2).le

/-- **No places beat the classical value**, for any weight. -/
theorem placedW_ge (hv : ContinuousOn v (Icc 0 1)) (hpos : ∀ y ∈ Icc (0:ℝ) 1, 0 < v y)
    (h : H1Density f) (hc : 0 < c) (hr : Placement r c) (hx : 0 < x) :
    baselineW v f ≤ placedCostW v f r x := by
  rw [baselineW_integral, placedCostW_integral hv h hc hr]
  exact integral_mono_ae (weight_int hv (target_int h)) (weight_int hv (pointCost_int h hc hr))
    (pointW_ge hpos h hc hr hx)

/-- **The best number and places of the bins are the same for every weight.** -/
theorem placedW_eq_iff (hv : ContinuousOn v (Icc 0 1)) (hpos : ∀ y ∈ Icc (0:ℝ) 1, 0 < v y)
    (h : H1Density f) (hc : 0 < c) (hr : Placement r c) (hx : 0 < x) :
    placedCostW v f r x = baselineW v f ↔
      ∀ᵐ y ∂unitVol, (deriv f y)^2 = 6 * f y * (x * r y)^3 := by
  rw [← placedCost_eq_iff h hc hr hx, baselineW_integral, placedCostW_integral hv h hc hr,
    baseline_integral, placedCost_integral h hc hr, eq_comm (a := ∫ y, v y * _ ∂unitVol),
    eq_comm (a := ∫ y, pointCost f r x y ∂unitVol),
    integral_eq_iff_of_ae_le (weight_int hv (target_int h)) (weight_int hv (pointCost_int h hc hr))
      (pointW_ge hpos h hc hr hx),
    integral_eq_iff_of_ae_le (target_int h) (pointCost_int h hc hr) (point_ge h hc hr hx)]
  refine eventually_congr ?_
  filter_upwards [unit_mem'] with y hy
  exact mul_right_inj' (hpos y hy).ne'

/-! ### The weight 1/f and a given number of bins -/

theorem theta_cube {y : ℝ} (hy : 0 < f y) : theta f y ^ 3 = (deriv f y)^2 / f y := by
  have : 0 ≤ |deriv f y|^2 / f y := by positivity
  rw [theta, ← Real.rpow_natCast, ← Real.rpow_mul (by exact this)]
  norm_num

/-- The limit in `placed_weighted` for v = 1/f. -/
theorem chi_cost (hf : ∀ y ∈ Icc (0:ℝ) 1, 0 < f y) (hr : Placement r c) :
    placedCostW (fun y => 1 / f y) f r x =
      (∫ y in (0:ℝ)..1, theta f y ^ 3 / r y ^ 2) / (12*x^2) + x := by
  have e1 : ∫ y in (0:ℝ)..1, 1 / f y * ((deriv f y)^2/(r y)^2) =
      ∫ y in (0:ℝ)..1, theta f y ^ 3 / r y ^ 2 :=
    intervalIntegral.integral_congr fun y hy => by
      rw [uIcc_of_le zero_le_one] at hy
      simp only [theta_cube (hf y hy)]; field_simp
  have e2 : ∫ y in (0:ℝ)..1, 1 / f y * f y * r y = 1 := by
    refine Eq.trans (intervalIntegral.integral_congr fun y hy => ?_) hr.mass
    rw [uIcc_of_le zero_le_one] at hy
    simp only [one_div_mul_cancel (hf y hy).ne', one_mul]
  rw [placedCostW, e1, e2, mul_one, div_div]

/-- **Bins fixed before the data, for ∫ (H - f)²/f.** With x n^(1/3) bins placed by r ≥ c > 0 the
limit is ∫ θ³/r² / (12x²) + x. -/
theorem chi_placed (h : H1Density f) (hf : ∀ y ∈ Icc (0:ℝ) 1, 0 < f y) (hc : 0 < c)
    (hr : Placement r c) {p : ℕ → ℕ → ℝ} (hp : ∀ K, 0 < K → PlacedBy r (p K) K) (hx : 0 < x)
    {K : ℕ → ℕ} (hK : Tendsto (fun n : ℕ => (K n:ℝ)/(n:ℝ)^(1/3:ℝ)) atTop (𝓝 x)) :
    Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) *
      ∫ X, lossW (fun y => 1 / f y) f X (binsOf (p (K n)) (K n)) ∂sampleLaw f n) atTop
      (𝓝 ((∫ y in (0:ℝ)..1, theta f y ^ 3 / r y ^ 2) / (12*x^2) + x)) := by
  have h1 := placed_weighted (chi_cont h hf) (fun y hy => one_div_pos.2 (hf y hy)) h hc hr hp hx hK
  rwa [chi_cost hf hr] at h1

theorem cube_int (h : H1Density f) (hf : ∀ y ∈ Icc (0:ℝ) 1, 0 < f y) (hc : 0 < c)
    (hr : Placement r c) : Integrable (fun y => theta f y ^ 3 / r y ^ 2) unitVol := by
  refine (weight_int (chi_cont h hf) (ratio_int h hc hr)).congr ?_
  filter_upwards [unit_mem'] with y hy
  have := hf y hy
  rw [theta_cube this]; field_simp

theorem cube_line {s t u : ℝ} (hs : 0 < s) : u^3/s^2 - (3*t^2*u - 2*t^3*s) =
    (u - t*s)^2 * (u + 2*(t*s)) / s^2 := by field_simp; ring

/-- The line below θ³/r², with integral Θ³. -/
theorem line_int (h : H1Density f) (hf : ∀ y ∈ Icc (0:ℝ) 1, 0 < f y) (hr : Placement r c) :
    let Θ := ∫ y in (0:ℝ)..1, theta f y
    Integrable (fun y => 3*Θ^2*theta f y - 2*Θ^3*r y) unitVol ∧
      ∫ y, (3*Θ^2*theta f y - 2*Θ^3*r y) ∂unitVol = Θ^3 := by
  intro Θ
  have i1 := (theta_int h hf).const_mul (3*Θ^2)
  have i2 : Integrable (fun y => 2*Θ^3*r y) unitVol := (hr.int.1 : Integrable r unitVol).const_mul _
  refine ⟨i1.sub i2, ?_⟩
  rw [integral_sub i1 i2, integral_const_mul, integral_const_mul, ← unit_integral, ← unit_integral,
    hr.mass]
  ring

theorem line_le (h : H1Density f) (hc : 0 < c) (hr : Placement r c) {t : ℝ} (ht : 0 ≤ t) :
    ∀ᵐ y ∂unitVol, 3*t^2*theta f y - 2*t^3*r y ≤ theta f y ^ 3 / r y ^ 2 := by
  filter_upwards [theta_nonneg h, hr.low] with y h1 h2
  have h3 := hc.trans_le h2
  rw [← sub_nonneg, cube_line h3]
  positivity

/-- **The best places for ∫ (H - f)²/f and a given number of bins: the value.** -/
theorem chi_places_ge (h : H1Density f) (hf : ∀ y ∈ Icc (0:ℝ) 1, 0 < f y) (hc : 0 < c)
    (hr : Placement r c) :
    (∫ y in (0:ℝ)..1, theta f y)^3 ≤ ∫ y in (0:ℝ)..1, theta f y ^ 3 / r y ^ 2 := by
  obtain ⟨h1, h2⟩ := line_int h hf hr
  have h0 : 0 ≤ ∫ y in (0:ℝ)..1, theta f y := by
    rw [unit_integral]; exact integral_nonneg_of_ae (theta_nonneg h)
  conv_lhs => rw [← h2]
  rw [unit_integral (fun y => theta f y ^ 3 / r y ^ 2)]
  exact integral_mono_ae h1 (cube_int h hf hc hr) (line_le h hc hr h0)

/-- **The best places are proportional to θ, and no others are best.** -/
theorem chi_places_eq_iff (h : H1Density f) (hf : ∀ y ∈ Icc (0:ℝ) 1, 0 < f y) (hc : 0 < c)
    (hr : Placement r c) (hΘ : 0 < ∫ y in (0:ℝ)..1, theta f y) :
    ∫ y in (0:ℝ)..1, theta f y ^ 3 / r y ^ 2 = (∫ y in (0:ℝ)..1, theta f y)^3 ↔
      ∀ᵐ y ∂unitVol, r y = theta f y / ∫ y in (0:ℝ)..1, theta f y := by
  obtain ⟨h1, h2⟩ := line_int h hf hr
  rw [eq_comm]
  conv_lhs => rw [← h2]
  rw [unit_integral (fun y => theta f y ^ 3 / r y ^ 2),
    integral_eq_iff_of_ae_le h1 (cube_int h hf hc hr) (line_le h hc hr hΘ.le)]
  refine eventually_congr ?_
  filter_upwards [theta_nonneg h, hr.low] with y h3 h4
  have h5 := hc.trans_le h4
  have h6 := mul_pos hΘ h5
  rw [eq_comm, ← sub_eq_zero, cube_line h5, eq_div_iff hΘ.ne', div_eq_zero_iff,
    or_iff_left (by positivity), mul_eq_zero, or_iff_left (by positivity), pow_eq_zero_iff two_ne_zero,
    sub_eq_zero, mul_comm (r y), eq_comm]

/-- **If θ is bounded below, bins placed by θ attain the best value** Θ³/(12x²) + x. -/
theorem chi_theta_placed (h : H1Density f) (hf : ∀ y ∈ Icc (0:ℝ) 1, 0 < f y) (hc : 0 < c)
    (hl : ∀ᵐ y ∂unitVol, c ≤ theta f y) :
    let Θ := ∫ y in (0:ℝ)..1, theta f y
    0 < Θ ∧ Placement (fun y => theta f y / Θ) (c/Θ) ∧
    ∀ {p : ℕ → ℕ → ℝ}, (∀ K, 0 < K → PlacedBy (fun y => theta f y / Θ) (p K) K) → ∀ {x : ℝ}, 0 < x →
      ∀ {K : ℕ → ℕ}, Tendsto (fun n : ℕ => (K n:ℝ)/(n:ℝ)^(1/3:ℝ)) atTop (𝓝 x) →
      Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) *
        ∫ X, lossW (fun y => 1 / f y) f X (binsOf (p (K n)) (K n)) ∂sampleLaw f n) atTop
        (𝓝 (Θ^3 / (12*x^2) + x)) := by
  intro Θ
  have hi := theta_int h hf
  have hΘ : 0 < Θ := by
    refine hc.trans_le ?_
    have := integral_mono_ae (integrable_const c) hi hl
    rw [integral_const] at this
    simpa [unitVol, Θ, unit_integral] using this
  have hr : Placement (fun y => theta f y / Θ) (c/Θ) := by
    refine ⟨((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2 hi).div_const _,
      hl.mono fun y hy => div_le_div_of_nonneg_right hy hΘ.le, ?_⟩
    rw [intervalIntegral.integral_div]; exact div_self hΘ.ne'
  refine ⟨hΘ, hr, fun hp x hx K hK => ?_⟩
  have h1 := chi_placed h hf (by positivity) hr hp hx hK
  rwa [(chi_places_eq_iff h hf (by positivity) hr hΘ).2 (ae_of_all _ fun _ => rfl)] at h1

/-- **The value is the infimum.** If f is not uniform, some density r bounded below comes within ε
of it, also when θ has zeros. -/
theorem chi_places_near (h : H1Density f) (hf : ∀ y ∈ Icc (0:ℝ) 1, 0 < f y)
    (hΘ : 0 < ∫ y in (0:ℝ)..1, theta f y) {ε : ℝ} (hε : 0 < ε) :
    ∃ c > 0, ∃ r, Placement r c ∧
      ∫ y in (0:ℝ)..1, theta f y ^ 3 / r y ^ 2 ≤ (∫ y in (0:ℝ)..1, theta f y)^3 + ε := by
  set Θ := ∫ y in (0:ℝ)..1, theta f y with hΘd
  have hi := theta_int h hf
  have hlim : Tendsto (fun η : ℝ => Θ^3/(1-η)^2) (𝓝[>] 0) (𝓝 (Θ^3)) := by
    have hd : Continuous fun η : ℝ => (1-η)^2 := by fun_prop
    have h1 := (tendsto_const_nhds (x := Θ^3)).div (hd.tendsto 0) (by norm_num)
    rw [sub_zero, one_pow, div_one] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  have hone : ∀ᶠ η : ℝ in 𝓝[>] 0, η < 1 := nhdsWithin_le_nhds (Iio_mem_nhds one_pos)
  obtain ⟨η, h1, h2, h3⟩ := ((hlim.eventually (gt_mem_nhds (show Θ^3 < Θ^3 + ε by linarith))).and
    (hone.and self_mem_nhdsWithin)).exists
  have h3 : 0 < η := h3
  have hii : IntervalIntegrable (theta f) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2 hi
  have hr : Placement (fun y => (1-η)/Θ * theta f y + η) η := by
    refine ⟨(hii.const_mul _).add intervalIntegrable_const, ?_, ?_⟩
    · filter_upwards [theta_nonneg h] with y hy
      have : 0 ≤ (1-η)/Θ * theta f y := mul_nonneg (div_nonneg (by linarith) hΘ.le) hy
      linarith
    · rw [intervalIntegral.integral_add (hii.const_mul _) intervalIntegrable_const,
        intervalIntegral.integral_const_mul, ← hΘd, div_mul_cancel₀ _ hΘ.ne']
      simp
  refine ⟨η, h3, _, hr, le_trans ?_ h1.le⟩
  have e : Θ^3/(1-η)^2 = ∫ y, Θ^2/(1-η)^2 * theta f y ∂unitVol := by
    rw [integral_const_mul, ← unit_integral, ← hΘd]; ring
  rw [e, unit_integral]
  refine integral_mono_ae (cube_int h hf h3 hr) (hi.const_mul _) ?_
  filter_upwards [theta_nonneg h] with y hy
  have h4 : 0 < 1-η := by linarith
  rcases hy.eq_or_lt with h0 | h0
  · simp [← h0]
  have h5 : 0 < (1-η)/Θ * theta f y := by positivity
  calc theta f y ^ 3 / ((1-η)/Θ * theta f y + η)^2 ≤ theta f y ^ 3 / ((1-η)/Θ * theta f y)^2 := by
        gcongr; linarith
    _ = Θ^2/(1-η)^2 * theta f y := by field_simp

end OracleCount.LossWeight
