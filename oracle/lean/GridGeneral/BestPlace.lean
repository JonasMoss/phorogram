module

public import GridGeneral.BestBudget
public import GridGeneral.PlacedDual

/-! # The best placement exists and is unique

The placements here are all integrable ρ ≥ 0 with integral 1 (`Alloc`). They need not be bounded
below. `placeCost a b s` is the grid constant with s knots per length. Without knots it is infinite
if the slope and the density are not zero. `placeRisk` is its integral with values in [0,∞].

`exists_best_place`: if φ > `sharpC` and f in H¹[0,1] is not uniform, then for every budget l > 0
there is a price μ > 0 such that ρ = θ R(f/μ)/l, with θ = (f'²/f)^(1/3), has the least
`placeRisk` of all placements, and every other best placement equals it almost everywhere.

The proof is weak duality. At the price μ the integrand is smallest at ρ, point by point. The
minimizer is unique away from the jumps of R, and there the slope is zero. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.GridGeneral
open GeneralPilot SharpRisk
variable {f g ρ : ℝ → ℝ} {a b l s μ : ℝ}

/-! ### Costs -/

open scoped Classical in
/-- Cost per length with s knots per length, for slope a and density b. -/
def placeCost (a b s : ℝ) : ℝ≥0∞ :=
  if 0 < s then ENNReal.ofReal (gridC a b (1/s)) else if a = 0 ∨ b = 0 then 0 else ⊤

theorem placeCost_pos (a b : ℝ) (hs : 0 < s) :
    placeCost a b s = ENNReal.ofReal (gridC a b (1/s)) := by rw [placeCost, ite_eq_left hs]

/-- A flat density costs nothing. -/
theorem gridC_flat (hb : 0 ≤ b) {d : ℝ} (hd : 0 < d) : gridC 0 b d = 0 := by
  refine le_antisymm ?_ (gridC_nonneg 0 hb hd.le)
  have h1 : Tendsto (fun m : ℕ => b / (m*d)) atTop (𝓝 0) :=
    (tendsto_natCast_atTop_atTop.atTop_mul_const hd).const_div_atTop b
  refine ge_of_tendsto h1 ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  refine (gridC_le 0 hb hd.le hm).trans (div_le_div_of_nonneg_right ?_ (by positivity))
  simpa using modelRisk_one_step 0 b d hm

theorem placeCost_flat (hb : 0 ≤ b) (s : ℝ) : placeCost 0 b s = 0 := by
  by_cases hs : 0 < s
  · rw [placeCost_pos 0 b hs, gridC_flat hb (one_div_pos.2 hs), ENNReal.ofReal_zero]
  · rw [placeCost, ite_eq_right hs, ite_eq_left (Or.inl rfl)]

theorem placeCost_none (ha : 0 < a) (hb : 0 < b) (hs : s ≤ 0) : placeCost a b s = ⊤ := by
  rw [placeCost, ite_eq_right hs.not_gt, ite_eq_right (by simp [ha.ne', hb.ne'])]

/-- Cost plus price, for a sloped density and s > 0 knots per length. -/
theorem priced (ha : 0 < a) (hb : 0 < b) (hs : 0 < s) (hμ : 0 < μ) :
    placeCost a b s + ENNReal.ofReal (μ*s) = ENNReal.ofReal (unitOf a b * μ *
      (b/μ * phi (s/unitOf a b) + s/unitOf a b)) := by
  have hu := unitOf_pos ha hb
  have h1 := gridC_phi ha hb (div_pos hs hu)
  rw [mul_div_cancel₀ _ hu.ne'] at h1
  rw [placeCost_pos a b hs, ← ENNReal.ofReal_add (gridC_nonneg a hb.le (by positivity))
    (by positivity), h1]
  congr 1; field_simp

/-- Best number of knots per length at the price μ. -/
def bestS (a b μ : ℝ) : ℝ := unitOf a b * bestR (b/μ)

theorem bestS_flat (b μ : ℝ) : bestS 0 b μ = 0 := by rw [bestS, unitOf_zero, zero_mul]

theorem bestS_pos (ha : 0 < a) (hb : 0 < b) (hμ : 0 < μ) : 0 < bestS a b μ :=
  mul_pos (unitOf_pos ha hb) (bestR_spec (div_pos hb hμ)).1

theorem placeCost_best_ne_top (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : b = 0 → a = 0) (hμ : 0 < μ) :
    placeCost a b (bestS a b μ) ≠ ⊤ := by
  rcases ha.eq_or_lt with rfl | ha
  · rw [placeCost_flat hb]; exact ENNReal.zero_ne_top
  · have hb' := hb.lt_of_ne fun h => ha.ne' (hab h.symm)
    rw [placeCost_pos a b (bestS_pos ha hb' hμ)]; exact ENNReal.ofReal_ne_top

/-- `bestS` minimizes cost plus price. -/
theorem best_point (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : b = 0 → a = 0) (hμ : 0 < μ) (s : ℝ) :
    placeCost a b (bestS a b μ) + ENNReal.ofReal (μ * bestS a b μ) ≤
      placeCost a b s + ENNReal.ofReal (μ*s) := by
  rcases ha.eq_or_lt with rfl | ha
  · rw [placeCost_flat hb, bestS_flat, mul_zero, ENNReal.ofReal_zero, zero_add]
    exact zero_le
  have hb' := hb.lt_of_ne fun h => ha.ne' (hab h.symm)
  rcases le_or_gt s 0 with hs | hs
  · rw [placeCost_none ha hb' hs, top_add]; exact le_top
  have hu := unitOf_pos ha hb'
  rw [priced ha hb' hs hμ, priced ha hb' (bestS_pos ha hb' hμ) hμ]
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [bestS, mul_div_cancel_left₀ _ hu.ne']
  exact (bestR_spec (div_pos hb' hμ)).2 _ (div_pos hs hu)

/-- It is the only minimizer away from the jumps. -/
theorem best_point_unique (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : b = 0 → a = 0) (hμ : 0 < μ)
    (hj : b/μ ∈ jumps → a = 0) (hs : 0 ≤ s) (h : placeCost a b (bestS a b μ) +
      ENNReal.ofReal (μ * bestS a b μ) = placeCost a b s + ENNReal.ofReal (μ*s)) :
    s = bestS a b μ := by
  rcases ha.eq_or_lt with rfl | ha
  · rw [placeCost_flat hb, placeCost_flat hb, bestS_flat, mul_zero, ENNReal.ofReal_zero,
      zero_add, zero_add] at h
    have h1 := ENNReal.ofReal_eq_zero.1 h.symm
    rw [bestS_flat]
    exact le_antisymm (nonpos_of_mul_nonpos_right h1 hμ) hs
  have hb' := hb.lt_of_ne fun h => ha.ne' (hab h.symm)
  have hu := unitOf_pos ha hb'
  have ht := div_pos hb' hμ
  rcases hs.eq_or_lt with rfl | hs
  · rw [placeCost_none ha hb' le_rfl, top_add] at h
    exact absurd h (ENNReal.add_ne_top.2 ⟨placeCost_best_ne_top ha.le hb hab hμ,
      ENNReal.ofReal_ne_top⟩)
  have hr := bestR_spec ht
  have h0 (r : ℝ) (hr : 0 < r) : 0 ≤ b/μ * phi r + r :=
    add_nonneg (mul_nonneg ht.le (phi_nonneg hr)) hr.le
  have hq := div_pos hs hu
  rw [priced ha hb' hs hμ, priced ha hb' (bestS_pos ha hb' hμ) hμ, bestS,
    mul_div_cancel_left₀ _ hu.ne', ENNReal.ofReal_eq_ofReal_iff
      (mul_nonneg (by positivity) (h0 _ hr.1)) (mul_nonneg (by positivity) (h0 _ hq))] at h
  have h1 := mul_left_cancel₀ (by positivity : unitOf a b * μ ≠ 0) h
  have h2 : IsBest (b/μ) (s/unitOf a b) := ⟨hq, fun t ht' => h1.symm.le.trans (hr.2 t ht')⟩
  have h3 := best_unique ht (fun hmem => ha.ne' (hj hmem)) h2
  rw [bestS, ← h3, mul_div_cancel₀ _ hu.ne']

/-! ### Measurability -/

/-- The grid constant as a function of slope, density and knots per length, for s > 0. -/
def gridM (p : (ℝ × ℝ) × ℝ) : ℝ := ⨅ m : {m : ℕ // 0 < m},
  modelRisk (p.1.1 * (1/p.2)^(3/2:ℝ)) p.1.2 1 m.1 / (m.1 * (1/p.2))

theorem gridM_measurable : Measurable gridM := by
  have h0 : Measurable fun p : (ℝ × ℝ) × ℝ => 1/p.2 := measurable_snd.const_div 1
  have h1 : Measurable fun p : (ℝ × ℝ) × ℝ => p.1.1 * (1/p.2)^(3/2:ℝ) :=
    measurable_fst.fst.mul (h0.pow_const _)
  exact Measurable.iInf fun m => (modelRisk_measurable h1 measurable_fst.snd 1 m.1).div
    (h0.const_mul _)

theorem gridM_eq (a b : ℝ) (hs : 0 < s) : gridM ((a, b), s) = gridC a b (1/s) := by
  unfold gridM gridC
  exact iInf_congr fun m => by rw [modelRisk_mesh a b (one_div_pos.2 hs).le]

theorem placeCost_measurable : Measurable fun p : (ℝ × ℝ) × ℝ => placeCost p.1.1 p.1.2 p.2 := by
  classical
  have h3 : Measurable fun p : (ℝ × ℝ) × ℝ => if p.1.1 = 0 ∨ p.1.2 = 0 then (0:ℝ≥0∞) else ⊤ :=
    Measurable.ite ((measurableSet_eq_fun measurable_fst.fst measurable_const).union
      (measurableSet_eq_fun measurable_fst.snd measurable_const)) measurable_const measurable_const
  have h4 : (fun p : (ℝ × ℝ) × ℝ => placeCost p.1.1 p.1.2 p.2) = fun p =>
      if 0 < p.2 then ENNReal.ofReal (gridM p) else if p.1.1 = 0 ∨ p.1.2 = 0 then 0 else ⊤ := by
    funext ⟨⟨a, b⟩, s⟩
    by_cases hs : 0 < s
    · simp only [placeCost_pos a b hs, ite_eq_left hs, gridM_eq a b hs]
    · simp only [placeCost, ite_eq_right hs]
  rw [h4]
  exact Measurable.ite (measurableSet_lt measurable_const measurable_snd)
    gridM_measurable.ennreal_ofReal h3

/-! ### Placements without a lower bound -/

/-- An integrable ρ ≥ 0 on [0,1] with integral 1. -/
structure Alloc (ρ : ℝ → ℝ) : Prop where
  int : Integrable ρ unitVol
  nonneg : ∀ᵐ x ∂unitVol, 0 ≤ ρ x
  mass : ∫ x, ρ x ∂unitVol = 1

/-- The limit constant of ρ with budget l, with values in [0,∞]. -/
def placeRisk (f g ρ : ℝ → ℝ) (l : ℝ) : ℝ≥0∞ :=
  ∫⁻ x, placeCost |g x| (f x) (l * ρ x) ∂unitVol

/-- The best placement at the price μ: θ R(f/μ)/l. -/
def bestPlace (f g : ℝ → ℝ) (μ l x : ℝ) : ℝ := unitOf |g x| (f x) * bestR (f x / μ) / l

theorem mul_bestPlace (hl : 0 < l) (x : ℝ) :
    l * bestPlace f g μ l x = bestS |g x| (f x) μ := mul_div_cancel₀ _ hl.ne'

theorem Alloc.price (h : Alloc ρ) (hl : 0 < l) (hμ : 0 < μ) :
    ∫⁻ x, ENNReal.ofReal (μ * (l * ρ x)) ∂unitVol = ENNReal.ofReal (μ*l) := by
  rw [← ofReal_integral_eq_lintegral_ofReal ((h.int.const_mul l).const_mul μ)
    (h.nonneg.mono fun x hx => mul_nonneg hμ.le (mul_nonneg hl.le hx)), integral_const_mul,
    integral_const_mul, h.mass, mul_one]

theorem Alloc.priced (h : Alloc ρ) (f g : ℝ → ℝ) (hl : 0 < l) (hμ : 0 < μ) :
    ∫⁻ x, (placeCost |g x| (f x) (l * ρ x) + ENNReal.ofReal (μ * (l * ρ x))) ∂unitVol =
      placeRisk f g ρ l + ENNReal.ofReal (μ*l) := by
  rw [lintegral_add_right' _ (((h.int.aestronglyMeasurable.aemeasurable.const_mul l).const_mul
    μ).ennreal_ofReal), h.price hl hμ, placeRisk]

theorem unit_alloc : Alloc fun _ => 1 :=
  ⟨integrable_const _, ae_of_all _ fun _ => zero_le_one, by
    have := uniform_placement.mass
    rwa [intervalIntegral.integral_of_le zero_le_one] at this⟩

theorem unit_risk_ne_top (hD : Dens f g) (hl : 0 < l) : placeRisk f g (fun _ => 1) l ≠ ⊤ := by
  have h1 := (uniform_placement.meshFn one_pos hl).grid_integrable hD
  have h2 := h1.lintegral_lt_top.ne
  simp only [mul_one] at h2
  simpa only [placeRisk, mul_one, placeCost_pos _ _ hl] using h2

section
variable (hD : Dens f g) (hl : 0 < l) (hμ : 0 < μ) (hb : budget f g μ = l)
include hD hl hμ hb

theorem bestPlace_alloc : Alloc (bestPlace f g μ l) := by
  refine ⟨(spend_integrable hD hμ).div_const l, ae_of_all _ fun x =>
    div_nonneg (spend_nonneg hD μ x) hl.le, ?_⟩
  change ∫ x, spend f g μ x / l ∂unitVol = 1
  rw [integral_div]
  exact (congrArg (· / l) hb).trans (div_self hl.ne')

omit hb in
/-- The integrand at the best placement is smallest almost everywhere. -/
theorem best_ae (ρ : ℝ → ℝ) : ∀ᵐ x ∂unitVol, placeCost |g x| (f x) (l * bestPlace f g μ l x) +
      ENNReal.ofReal (μ * (l * bestPlace f g μ l x)) ≤
    placeCost |g x| (f x) (l * ρ x) + ENNReal.ofReal (μ * (l * ρ x)) := by
  filter_upwards [level_one hD 0] with x hx
  rw [mul_bestPlace hl]
  exact best_point (abs_nonneg _) (hD.nonneg x) (fun h => by rw [hx h, abs_zero]) hμ _

theorem bestPlace_le (hρ : Alloc ρ) : placeRisk f g (bestPlace f g μ l) l ≤ placeRisk f g ρ l := by
  have h1 := lintegral_mono_ae (best_ae hD hl hμ ρ)
  rw [(bestPlace_alloc hD hl hμ hb).priced f g hl hμ, hρ.priced f g hl hμ] at h1
  exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).1 h1

theorem bestPlace_ne_top : placeRisk f g (bestPlace f g μ l) l ≠ ⊤ :=
  ne_top_of_le_ne_top (unit_risk_ne_top hD hl) (bestPlace_le hD hl hμ hb unit_alloc)

theorem bestPlace_unique (hρ : Alloc ρ)
    (h : placeRisk f g ρ l = placeRisk f g (bestPlace f g μ l) l) :
    ρ =ᵐ[unitVol] bestPlace f g μ l := by
  have hA := bestPlace_alloc hD hl hμ hb
  have hm := hρ.int.aestronglyMeasurable.aemeasurable.const_mul l
  have h1 := ae_eq_of_ae_le_of_lintegral_le (best_ae hD hl hμ ρ)
    (by rw [hA.priced f g hl hμ]
        exact ENNReal.add_ne_top.2 ⟨bestPlace_ne_top hD hl hμ hb, ENNReal.ofReal_ne_top⟩)
    ((placeCost_measurable.comp_aemeasurable ((dens_aemeas hD).prodMk hm)).add
      (hm.const_mul μ).ennreal_ofReal)
    (by rw [hA.priced f g hl hμ, hρ.priced f g hl hμ, h])
  have hN : ((fun y => y * μ) '' jumps).Countable := jumps_countable.image _
  filter_upwards [h1, hρ.nonneg, level_one hD 0, level_slope hD hN] with x h2 h3 h4 h5
  rw [mul_bestPlace hl] at h2
  have h6 := best_point_unique (abs_nonneg _) (hD.nonneg x) (fun h => by rw [h4 h, abs_zero]) hμ
    (fun hj => by rw [h5 ⟨_, hj, div_mul_cancel₀ _ hμ.ne'⟩, abs_zero]) (mul_nonneg hl.le h3) h2
  rw [← mul_bestPlace hl] at h6
  exact mul_left_cancel₀ hl.ne' h6

end

/-! ### Densities in H¹[0,1] -/

/-- The uniform density is the only one with slope zero almost everywhere. -/
theorem not_flat (hD : Dens f g) (hne : ¬ ∀ x ∈ Icc (0:ℝ) 1, f x = 1) :
    ¬ ∀ᵐ x ∂unitVol, g x = 0 := by
  intro h
  have h' : ∀ᵐ x ∂volume.restrict (Ioc (0:ℝ) 1), g x = 0 := h
  have h1 : ∀ x ∈ Icc (0:ℝ) 1, f x = f 0 := by
    intro x hx
    rw [← sub_eq_zero, hD.ftc 0 x, intervalIntegral.integral_of_le hx.1]
    exact integral_eq_zero_of_ae (ae_restrict_of_ae_restrict_of_subset
      (Ioc_subset_Ioc_right hx.2) h')
  have h2 : ∫ x in (0:ℝ)..1, f x = f 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => f 0) (by
      rw [uIcc_of_le zero_le_one]; exact h1), intervalIntegral.integral_const]
    simp
  rw [hD.mass] at h2
  exact hne fun x hx => (h1 x hx).trans h2.symm

/-- f and its extension agree on [0,1], with the slopes. -/
theorem ext_ae (f : ℝ → ℝ) : ∀ᵐ x ∂unitVol, ext f x = f x ∧
    (Ioc (0:ℝ) 1).indicator (deriv f) x = deriv f x :=
  (ae_restrict_mem measurableSet_Ioc).mono fun _ hx =>
    ⟨ext_eq (Ioc_subset_Icc_self hx), indicator_of_mem hx _⟩

theorem ext_placeRisk (f ρ : ℝ → ℝ) (l : ℝ) :
    placeRisk (ext f) ((Ioc (0:ℝ) 1).indicator (deriv f)) ρ l = placeRisk f (deriv f) ρ l :=
  lintegral_congr_ae ((ext_ae f).mono fun x hx => by dsimp only; rw [hx.1, hx.2])

theorem ext_bestPlace (f : ℝ → ℝ) (μ l : ℝ) :
    bestPlace (ext f) ((Ioc (0:ℝ) 1).indicator (deriv f)) μ l =ᵐ[unitVol]
      bestPlace f (deriv f) μ l :=
  (ext_ae f).mono fun x hx => by simp only [bestPlace, hx.1, hx.2]

theorem placeRisk_congr {ρ' : ℝ → ℝ} (h : ρ =ᵐ[unitVol] ρ') (f g : ℝ → ℝ) (l : ℝ) :
    placeRisk f g ρ l = placeRisk f g ρ' l :=
  lintegral_congr_ae (h.mono fun x hx => by dsimp only; rw [hx])

theorem Alloc.congr {ρ' : ℝ → ℝ} (h : Alloc ρ) (he : ρ =ᵐ[unitVol] ρ') : Alloc ρ' :=
  ⟨h.int.congr he, by filter_upwards [h.nonneg, he] with x h1 h2; rwa [← h2],
    (integral_congr_ae he).symm.trans h.mass⟩

/-- **The best placement exists and is unique.** -/
theorem exists_best_place (h : H1Density f) (hC : ∀ r, 0 < r → sharpC < phi r)
    (hne : ¬ ∀ x ∈ Icc (0:ℝ) 1, f x = 1) (hl : 0 < l) :
    ∃ μ > 0, Alloc (bestPlace f (deriv f) μ l) ∧
      placeRisk f (deriv f) (bestPlace f (deriv f) μ l) l ≠ ⊤ ∧
      ∀ ρ, Alloc ρ →
        placeRisk f (deriv f) (bestPlace f (deriv f) μ l) l ≤ placeRisk f (deriv f) ρ l ∧
        (placeRisk f (deriv f) ρ l = placeRisk f (deriv f) (bestPlace f (deriv f) μ l) l →
          ρ =ᵐ[unitVol] bestPlace f (deriv f) μ l) := by
  have hD := h.dens
  have hne' : ¬ ∀ x ∈ Icc (0:ℝ) 1, ext f x = 1 := fun h1 =>
    hne fun x hx => (ext_eq hx).symm.trans (h1 x hx)
  obtain ⟨μ, hμ, hb⟩ := exists_price hD hC (not_flat hD hne') hl
  have he := ext_bestPlace f μ l
  have h1 : placeRisk f (deriv f) (bestPlace f (deriv f) μ l) l = _ :=
    (placeRisk_congr he.symm f (deriv f) l).trans (ext_placeRisk f _ l).symm
  refine ⟨μ, hμ, (bestPlace_alloc hD hl hμ hb).congr he, ?_, fun ρ hρ => ⟨?_, fun h2 => ?_⟩⟩
  · rw [h1]; exact bestPlace_ne_top hD hl hμ hb
  · rw [h1, ← ext_placeRisk f ρ l]; exact bestPlace_le hD hl hμ hb hρ
  · rw [h1, ← ext_placeRisk f ρ l] at h2
    exact (bestPlace_unique hD hl hμ hb hρ h2).trans he

end OracleCount.GridGeneral
