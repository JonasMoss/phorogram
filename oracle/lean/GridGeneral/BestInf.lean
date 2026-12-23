module

public import GridGeneral.BestPlace

/-! # The infimum over placements bounded below

The limit theorem for the risk needs a placement ρ ≥ c > 0. The best placement is in general not of
this kind, but it is a limit of such placements: mix it with a small uniform share. The costs of
the mixtures converge at every point and are at most 4 times the cost of the best placement, so
their integrals converge. Hence the infimum of the limiting risks over all placements bounded below
is the least `placeRisk` (`placement_glb`). -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.GridGeneral
open GeneralPilot SharpRisk
variable {f g ρ r : ℝ → ℝ} {a b c l s s' μ : ℝ}

theorem gridC_real (hb : 0 ≤ b) (hs : 0 < s) : (placeCost a b s).toReal = gridC a b (1/s) := by
  rw [placeCost_pos a b hs, ENNReal.toReal_ofReal (gridC_nonneg a hb (by positivity))]

/-- For a placement bounded below `placeRisk` is the limit constant of the risk. -/
theorem Placement.placeRisk_eq (h : Placement r c) (hD : Dens f g) (hc : 0 < c) (hl : 0 < l) :
    placeRisk f g r l = ENNReal.ofReal (placedConst f g r l) := by
  have h1 := (h.meshFn hc hl).grid_integrable hD
  have h2 : ∀ᵐ x ∂unitVol, 0 < l * r x := h.low.mono fun x hx => mul_pos hl (hc.trans_le hx)
  rw [placedConst, intervalIntegral.integral_of_le zero_le_one]
  change _ = ENNReal.ofReal (∫ x, gridC |g x| (f x) (1 / (l * r x)) ∂unitVol)
  rw [ofReal_integral_eq_lintegral_ofReal h1 (h2.mono fun x hx =>
    gridC_nonneg _ (hD.nonneg x) (one_div_pos.2 hx).le), placeRisk]
  exact lintegral_congr_ae (h2.mono fun x hx => placeCost_pos _ _ hx)

theorem Placement.alloc (h : Placement r c) (hc : 0 ≤ c) : Alloc r :=
  ⟨h.int.1, h.low.mono fun _ hx => hc.trans hx, by
    have := h.mass
    rwa [intervalIntegral.integral_of_le zero_le_one] at this⟩

/-- The mixture with a uniform share. -/
theorem Alloc.mix (h : Alloc ρ) {ε : ℝ} (hε : ε ≤ 1) :
    Placement (fun x => (1-ε) * ρ x + ε) ε := by
  have h1 : IntervalIntegrable ρ volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2 h.int
  refine ⟨(h1.const_mul _).add intervalIntegrable_const, ?_, ?_⟩
  · filter_upwards [h.nonneg] with x hx
    exact le_add_of_nonneg_left (mul_nonneg (sub_nonneg.2 hε) hx)
  · have h2 : ∫ x in (0:ℝ)..1, ρ x = 1 := by
      rw [intervalIntegral.integral_of_le zero_le_one]; exact h.mass
    rw [intervalIntegral.integral_add (h1.const_mul _) intervalIntegrable_const,
      intervalIntegral.integral_const_mul, h2, intervalIntegral.integral_const]
    simp

/-- With at least half as many knots the cost is at most 4 times as large. -/
theorem gridC_half (ha : 0 ≤ a) (hb : 0 < b) (hs : 0 < s) (h : s/2 ≤ s') :
    gridC a b (1/s') ≤ 4 * gridC a b (1/s) := by
  have hs' : 0 < s' := (half_pos hs).trans_le h
  rcases ha.eq_or_lt with rfl | ha
  · rw [gridC_flat hb.le (one_div_pos.2 hs), gridC_flat hb.le (one_div_pos.2 hs'), mul_zero]
  have hu := unitOf_pos ha hb
  have e (t : ℝ) (ht : 0 < t) :
      gridC a b (1/t) = unitOf a b * (b * phi (t/unitOf a b)) := by
    have := gridC_phi ha hb (div_pos ht hu)
    rwa [mul_div_cancel₀ _ hu.ne'] at this
  have hq := div_pos hs hu
  have h0 := phi_nonneg hq
  have h1 : phi (s'/unitOf a b) ≤ 4 * phi (s/unitOf a b) := by
    rcases le_total (s/unitOf a b) (s'/unitOf a b) with h1 | h1
    · linarith [phi_le_two hq h1]
    · refine (phi_wider (div_pos hs' hu) h1).trans (mul_le_mul_of_nonneg_right ?_ h0)
      rw [div_div_div_cancel_right₀ hu.ne']
      have h2 : s/s' ≤ 2 := by rw [div_le_iff₀ hs']; linarith
      have h3 := pow_le_pow_left₀ (div_pos hs hs').le h2 2
      linarith
  rw [e s hs, e s' hs']
  have h2 := mul_le_mul_of_nonneg_left h1 (mul_pos hu hb).le
  linarith

theorem gridC_cont (ha : 0 ≤ a) (hb : 0 < b) (hs : 0 < s) :
    ContinuousAt (fun t => gridC a b (1/t)) s := by
  rcases ha.eq_or_lt with rfl | ha
  · refine (continuousAt_const (y := (0:ℝ))).congr ?_
    filter_upwards [Ioi_mem_nhds hs] with t ht
    exact (gridC_flat hb.le (one_div_pos.2 ht)).symm
  have hu := unitOf_pos ha hb
  have h1 : ContinuousAt (fun t => unitOf a b * (b * phi (t/unitOf a b))) s := by
    have h2 : ContinuousAt phi (s/unitOf a b) :=
      phi_cont.continuousAt (Ioi_mem_nhds (div_pos hs hu))
    exact continuousAt_const.mul (continuousAt_const.mul
      (ContinuousAt.comp (f := fun t => t/unitOf a b) h2 (continuousAt_id.div_const _)))
  refine h1.congr ?_
  filter_upwards [Ioi_mem_nhds hs] with t ht
  have := gridC_phi ha hb (div_pos ht hu)
  rwa [mul_div_cancel₀ _ hu.ne', eq_comm] at this

/-- **Mixtures come close.** Every placement of finite cost is a limit of placements bounded
below. -/
theorem mix_tendsto (hD : Dens f g) (hl : 0 < l) (hρ : Alloc ρ) (hfin : placeRisk f g ρ l ≠ ⊤) :
    Tendsto (fun ε : ℝ => placedConst f g (fun x => (1-ε) * ρ x + ε) l) (𝓝[>] 0)
      (𝓝 (placeRisk f g ρ l).toReal) := by
  have hm : AEMeasurable (fun x => placeCost |g x| (f x) (l * ρ x)) unitVol :=
    placeCost_measurable.comp_aemeasurable
      ((dens_aemeas hD).prodMk (hρ.int.aestronglyMeasurable.aemeasurable.const_mul l))
  have hfin' : ∫⁻ x, placeCost |g x| (f x) (l * ρ x) ∂unitVol ≠ ⊤ := hfin
  have hi : Integrable (fun x => (placeCost |g x| (f x) (l * ρ x)).toReal) unitVol :=
    integrable_toReal_of_lintegral_ne_top hm hfin'
  have he : (placeRisk f g ρ l).toReal =
      ∫ x, (placeCost |g x| (f x) (l * ρ x)).toReal ∂unitVol :=
    (integral_toReal hm (ae_lt_top' hm hfin')).symm
  -- at almost every x the slope is zero, or ρ > 0
  have hx : ∀ᵐ x ∂unitVol, g x = 0 ∨ 0 < f x ∧ 0 < ρ x := by
    filter_upwards [level_one hD 0, hρ.nonneg, ae_lt_top' hm hfin'] with x h1 h2 h3
    by_cases hg : g x = 0
    · exact Or.inl hg
    have hf := (hD.nonneg x).lt_of_ne fun h => hg (h1 h.symm)
    have h4 : l * ρ x ≤ 0 → placeCost |g x| (f x) (l * ρ x) = ⊤ :=
      placeCost_none (abs_pos.2 hg) hf
    exact Or.inr ⟨hf, h2.lt_of_ne fun h => h3.ne (h4 (by rw [← h, mul_zero]))⟩
  rw [he]
  have hc : ∀ ε : ℝ, placedConst f g (fun x => (1-ε) * ρ x + ε) l =
      ∫ x, gridC |g x| (f x) (1 / (l * ((1-ε) * ρ x + ε))) ∂unitVol := fun ε =>
    intervalIntegral.integral_of_le zero_le_one
  simp only [hc]
  have hsmall : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε ∧ ε ≤ 1/2 := by
    filter_upwards [Ioc_mem_nhdsGT (show (0:ℝ) < 1/2 by norm_num)] with ε h using h
  refine tendsto_integral_filter_of_dominated_convergence
    (fun x => 4 * (placeCost |g x| (f x) (l * ρ x)).toReal) ?_ ?_ (hi.const_mul 4) ?_
  · filter_upwards [hsmall] with ε hε
    exact (((hρ.mix (by linarith [hε.2])).meshFn hε.1 hl).grid_integrable hD).aestronglyMeasurable
  · filter_upwards [hsmall] with ε hε
    filter_upwards [hx, hρ.nonneg] with x h1 h2
    have h3 : 0 < l * ((1-ε) * ρ x + ε) := by
      have : 0 ≤ (1-ε) * ρ x := mul_nonneg (by linarith [hε.2]) h2
      have := hε.1; positivity
    rw [Real.norm_of_nonneg (gridC_nonneg _ (hD.nonneg x) (one_div_pos.2 h3).le)]
    rcases h1 with h1 | ⟨h1, h4⟩
    · rw [h1, abs_zero, gridC_flat (hD.nonneg x) (one_div_pos.2 h3)]; positivity
    · have h5 := mul_pos hl h4
      rw [gridC_real h1.le h5]
      refine gridC_half (abs_nonneg _) h1 h5 ?_
      nlinarith [hε.1, hε.2, mul_nonneg (sub_nonneg.2 hε.2) h5.le, mul_pos hl hε.1]
  · filter_upwards [hx, hρ.nonneg] with x h1 h2
    rcases h1 with h1 | ⟨h1, h4⟩
    · rw [h1, abs_zero, placeCost_flat (hD.nonneg x), ENNReal.toReal_zero]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hsmall] with ε hε
      have : 0 ≤ (1-ε) * ρ x := mul_nonneg (by linarith [hε.2]) h2
      have := hε.1
      exact (gridC_flat (hD.nonneg x) (by positivity)).symm
    · have h5 := mul_pos hl h4
      rw [gridC_real h1.le h5]
      have h6 : Tendsto (fun ε : ℝ => l * ((1-ε) * ρ x + ε)) (𝓝[>] 0) (𝓝 (l * ρ x)) :=
        (Continuous.tendsto' (by fun_prop) 0 _ (by ring)).mono_left nhdsWithin_le_nhds
      exact (gridC_cont (abs_nonneg _) h1 h5).tendsto.comp h6

/-- The limit constants of the placements bounded below. -/
def placedValues (f g : ℝ → ℝ) (l : ℝ) : Set ℝ :=
  {v | ∃ c > 0, ∃ r, Placement r c ∧ v = placedConst f g r l}

/-- If ρ is a best placement, its cost is the infimum over the placements bounded below. -/
theorem dens_glb (hD : Dens f g) (hl : 0 < l) (hρ : Alloc ρ) (hfin : placeRisk f g ρ l ≠ ⊤)
    (hmin : ∀ r, Alloc r → placeRisk f g ρ l ≤ placeRisk f g r l) :
    IsGLB (placedValues f g l) (placeRisk f g ρ l).toReal := by
  refine ⟨?_, fun v hv => ?_⟩
  · rintro _ ⟨c, hc, r, hr, rfl⟩
    have h1 := hmin r (hr.alloc hc.le)
    rw [hr.placeRisk_eq hD hc hl] at h1
    have h0 : 0 ≤ placedConst f g r l := by
      rw [placedConst, intervalIntegral.integral_of_le zero_le_one]
      exact integral_nonneg_of_ae (hr.low.mono fun x hx =>
        gridC_nonneg _ (hD.nonneg x) (one_div_pos.2 (mul_pos hl (hc.trans_le hx))).le)
    exact ENNReal.toReal_le_of_le_ofReal h0 h1
  · refine ge_of_tendsto (mix_tendsto hD hl hρ hfin) ?_
    filter_upwards [Ioc_mem_nhdsGT one_pos] with ε hε
    exact hv ⟨ε, hε.1, _, hρ.mix hε.2, rfl⟩

/-- **The infimum over placements bounded below is the least cost of all placements.** -/
theorem placement_glb (h : H1Density f) (hl : 0 < l) (hρ : Alloc ρ)
    (hfin : placeRisk f (deriv f) ρ l ≠ ⊤)
    (hmin : ∀ r, Alloc r → placeRisk f (deriv f) ρ l ≤ placeRisk f (deriv f) r l) :
    IsGLB {v | ∃ c > 0, ∃ r, Placement r c ∧
      v = ∫ x in (0:ℝ)..1, gridC |deriv f x| (f x) (1 / (l * r x))}
      (placeRisk f (deriv f) ρ l).toReal := by
  have h1 := dens_glb h.dens hl hρ (by rwa [ext_placeRisk]) fun r hr => by
    rw [ext_placeRisk, ext_placeRisk]; exact hmin r hr
  simp only [placedValues, ext_placedConst, ext_placeRisk] at h1
  exact h1

end OracleCount.GridGeneral
