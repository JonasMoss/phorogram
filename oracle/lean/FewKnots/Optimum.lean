module

public import FewKnots.Basic

/-! # The best density for few knots

∫ (f'/r)² ≥ I³ for every placement r, with I = ∫ |f'|^(2/3) (`best_density_lower`). The density
|f'|^(2/3)/I with a small uniform share comes arbitrarily close (`best_density_near`). -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.FewKnots
open GeneralPilot SharpRisk GridGeneral
variable {f r : ℝ → ℝ} {c : ℝ}

theorem slope_sq_int (h : H1Density f) : Integrable (fun x => deriv f x ^ 2) unitVol :=
  (dens_sq_int h.dens).congr ((GridGeneral.ext_ae f).mono fun x hx => by simp only [hx.2])

theorem ratio_int (h : H1Density f) (hc : 0 < c) (hr : Placement r c) :
    Integrable (fun x => deriv f x ^ 2 / r x ^ 2) unitVol := by
  have h1 := slope_sq_int h
  refine (h1.div_const (c^2)).mono' (h1.aestronglyMeasurable.aemeasurable.div
    ((hr.int.1.aestronglyMeasurable.aemeasurable).pow_const 2)).aestronglyMeasurable ?_
  filter_upwards [hr.low] with x hx
  rw [Real.norm_of_nonneg (by positivity)]
  gcongr

/-- **No placement beats I³.** -/
theorem best_density_lower (h : H1Density f) (hc : 0 < c) (hr : Placement r c) :
    (slopeI f)^3 ≤ ∫ x in (0:ℝ)..1, (deriv f x)^2 / (r x)^2 := by
  have hI := slopeI_nonneg f
  have hm : ∫ x, r x ∂unitVol = 1 := (hr.alloc hc.le).mass
  have h1 : ∫ x, 3 * (slopeI f)^2 * |deriv f x|^(2/3:ℝ) ∂unitVol ≤
      ∫ x, (deriv f x ^ 2 / r x ^ 2 + 2 * (slopeI f)^3 * r x) ∂unitVol := by
    refine integral_mono_ae ((slope_int h).const_mul _)
      ((ratio_int h hc hr).add (hr.int.1.const_mul _)) ?_
    filter_upwards [hr.low] with x hx
    have hr0 := hc.trans_le hx
    have h2 := price_ineq (b := |deriv f x|^(2/3:ℝ)) (by positivity) hI (one_div_pos.2 hr0)
    rw [cube_rpow] at h2
    have e : (deriv f x)^2/12 * (1/r x)^2 + (slopeI f)^3/6/(1/r x) =
        (deriv f x ^ 2 / r x ^ 2 + 2 * (slopeI f)^3 * r x)/12 := by field_simp; ring
    rw [e] at h2
    linarith
  rw [integral_const_mul, integral_add (ratio_int h hc hr) (hr.int.1.const_mul _),
    integral_const_mul, hm, ← slopeI_eq] at h1
  rw [intervalIntegral.integral_of_le zero_le_one]
  change _ ≤ ∫ x, deriv f x ^ 2 / r x ^ 2 ∂unitVol
  linarith

/-- **Some placement comes close to I³.** -/
theorem best_density_near (h : H1Density f) {ε : ℝ} (hε : 0 < ε) : ∃ c > 0, ∃ r, Placement r c ∧
    ∫ x in (0:ℝ)..1, (deriv f x)^2 / (r x)^2 ≤ (slopeI f)^3 + ε := by
  set I := slopeI f with hIdef
  have hw := slope_int h
  rcases (slopeI_nonneg f).eq_or_lt with h0 | hI
  · -- f' = 0 almost everywhere
    refine ⟨1, one_pos, _, uniform_placement, ?_⟩
    rw [slopeI_eq] at h0
    have h1 := (integral_eq_zero_iff_of_nonneg (fun x => by positivity) hw).1 h0.symm
    have h2 : ∫ x in (0:ℝ)..1, (deriv f x)^2 / (1:ℝ)^2 = 0 := by
      rw [intervalIntegral.integral_of_le zero_le_one]
      refine integral_eq_zero_of_ae (μ := unitVol) (h1.mono fun x hx => ?_)
      have hx : |deriv f x|^(2/3:ℝ) = 0 := hx
      simp only [← cube_rpow, hx]; simp
    rw [h2]
    have := slopeI_nonneg f
    positivity
  have hI : 0 < I := hI
  have hlim : Tendsto (fun η : ℝ => I^3/(1-η)^2) (𝓝[>] 0) (𝓝 (I^3)) := by
    have h1 : ContinuousAt (fun η : ℝ => I^3/(1-η)^2) 0 :=
      continuousAt_const.div (by fun_prop) (by norm_num)
    have h2 := h1.tendsto
    simp only [sub_zero, one_pow, div_one] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  obtain ⟨η, h1, h2⟩ := ((hlim.eventually (gt_mem_nhds (lt_add_of_pos_right _ hε))).and
    (Ioo_mem_nhdsGT one_pos)).exists
  have hwi : IntervalIntegrable (fun x => |deriv f x|^(2/3:ℝ)) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2 hw
  have hP := mixed_placement hwi (ae_of_all _ fun x => by positivity) hI h2.2.le
  refine ⟨η, h2.1, _, hP, le_trans ?_ h1.le⟩
  have hη : 0 < 1 - η := sub_pos.2 h2.2
  have e : I^3/(1-η)^2 = ∫ x, I^2/(1-η)^2 * |deriv f x|^(2/3:ℝ) ∂unitVol := by
    rw [integral_const_mul, ← slopeI_eq, ← hIdef]; ring
  rw [e, intervalIntegral.integral_of_le zero_le_one]
  refine integral_mono (μ := unitVol) (ratio_int h h2.1 hP) (hw.const_mul _) fun x => ?_
  dsimp only
  have h3 : 0 ≤ |deriv f x|^(2/3:ℝ) := by positivity
  rw [← cube_rpow]
  set b := |deriv f x|^(2/3:ℝ) with hb
  have h4 : mixed (fun x => |deriv f x|^(2/3:ℝ)) η x = (1-η) * (b/I) + η := rfl
  rw [h4]
  rcases h3.eq_or_lt with h5 | h5
  · rw [← h5]; simp
  calc b^3/((1-η) * (b/I) + η)^2 ≤ b^3/((1-η) * (b/I))^2 := by
        gcongr; exact le_add_of_nonneg_right h2.1.le
    _ = _ := by field_simp

end OracleCount.FewKnots
