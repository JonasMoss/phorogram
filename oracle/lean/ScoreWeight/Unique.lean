module

public import ScoreWeight.Lower

/-! # Another fixed density is strictly worse

`fatou_low`: the lower limit of √l times the excess of a fixed ρ is at least the integral of
c f^(1/2) |f'| ρ^(-1/2), by Fatou's lemma. `limit_strict`: this integral is larger than c J^(3/2)
unless ρ is the score weight. It is infinite if ρ = 0 on a set where f' ≠ 0. -/

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.ScoreWeight
open GridGeneral SharpRisk GeneralPilot
variable {f ρ : ℝ → ℝ} {a b c l r : ℝ}

/-- The limit of √l times the excess, c w^(3/2) ρ^(-1/2), with 0/0 = 0. -/
def limW (c : ℝ) (f ρ : ℝ → ℝ) (x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (c * (scoreW f x * √(scoreW f x))) / ENNReal.ofReal (√(ρ x))

/-- √l times the excess at a point. -/
def excW (f ρ : ℝ → ℝ) (l x : ℝ) : ℝ≥0∞ := ENNReal.ofReal (√l) *
  (placeCost |deriv f x| (f x) (l * ρ x) - ENNReal.ofReal (sharpC * freeW f x))

/-- The limit at one point with knots. -/
theorem point_tendsto (ha : 0 < a) (hb : 0 < b) (hr : 0 < r)
    (hφ : Tendsto (fun r : ℝ => √r * (GridGeneral.phi r - sharpC)) atTop (𝓝 c)) :
    Tendsto (fun l : ℝ => √l * (gridC a b (1/(l*r)) - sharpC * (b*a)^(2/3:ℝ))) atTop
      (𝓝 (c * (b^(1/3:ℝ) * a^(2/3:ℝ) * √(b^(1/3:ℝ) * a^(2/3:ℝ))) / √r)) := by
  obtain ⟨v, hv, e1, e2, e3, e4, -⟩ := point_scale ha hb
  have hθ := unitOf_pos ha hb
  rw [e3, e4]
  have hg (l : ℝ) (hl : 0 < l) := gridC_unit ha hb (mul_pos hl hr)
  set θ := unitOf a b
  have h1 : Tendsto (fun l : ℝ => l*r/θ) atTop atTop :=
    (tendsto_id.atTop_mul_const hr).atTop_div_const hθ
  have h2 := (hφ.comp h1).const_mul (θ*v^3*√θ/√r)
  have hsr := Real.sqrt_pos.2 hr
  have hsθ := Real.sqrt_pos.2 hθ
  have e : c * (θ*v^2 * √(θ*v^2)) / √r = θ*v^3*√θ/√r * c := by
    rw [Real.sqrt_mul hθ.le, Real.sqrt_sq hv.le]; ring
  rw [e]
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with l hl
  simp only [Function.comp]
  rw [hg l hl, e2, Real.sqrt_div (by positivity), Real.sqrt_mul hl.le]
  field_simp

theorem scoreW_pos {x : ℝ} (hf : 0 < f x) (hd : 0 < |deriv f x|) : 0 < scoreW f x := by
  unfold scoreW; positivity

/-- The limit at almost every point. -/
theorem excW_tendsto (h : H1Density f) (hc : 0 < c)
    (hφ : Tendsto (fun r : ℝ => √r * (GridGeneral.phi r - sharpC)) atTop (𝓝 c))
    (hρ : ∀ᵐ x ∂unitVol, 0 ≤ ρ x) :
    ∀ᵐ x ∂unitVol, Tendsto (fun l : ℝ => excW f ρ l x) atTop (𝓝 (limW c f ρ x)) := by
  filter_upwards [h1_ae h, hρ] with x h1 h2
  rcases (abs_nonneg (deriv f x)).eq_or_lt with h3 | h3
  · have e : limW c f ρ x = 0 := by
      simp only [limW, scoreW, ← h3]
      rw [Real.zero_rpow (by norm_num)]; simp
    rw [e]
    refine tendsto_const_nhds.congr fun l => ?_
    simp only [excW, ← h3]
    rw [placeCost_flat h1.1, zero_tsub, mul_zero]
  have hf := h1.1.lt_of_ne fun h4 => h3.ne' (h1.2 h4.symm)
  have hw := scoreW_pos hf h3
  rcases h2.eq_or_lt with h4 | h4
  · have e : limW c f ρ x = ⊤ := by
      simp only [limW, ← h4]
      rw [Real.sqrt_zero, ENNReal.ofReal_zero, ENNReal.div_zero]
      have := Real.sqrt_pos.2 hw
      exact (ENNReal.ofReal_pos.2 (by positivity)).ne'
    rw [e]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with l hl
    simp only [excW, ← h4]
    rw [mul_zero, placeCost_none h3 hf le_rfl, ENNReal.top_sub ENNReal.ofReal_ne_top,
      ENNReal.mul_top (ENNReal.ofReal_pos.2 (Real.sqrt_pos.2 hl)).ne']
  · have h5 := ENNReal.tendsto_ofReal (point_tendsto h3 hf h4 hφ)
    rw [ENNReal.ofReal_div_of_pos (Real.sqrt_pos.2 h4)] at h5
    refine h5.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with l hl
    have h6 := sharpC_nonneg
    have h7 : 0 ≤ freeW f x := Real.rpow_nonneg (mul_nonneg h1.1 (abs_nonneg _)) _
    rw [excW, placeCost_pos _ _ (mul_pos hl h4), ← ENNReal.ofReal_sub _ (by positivity),
      ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
    rfl

theorem excW_aemeas (h : H1Density f) (hρ : Integrable ρ unitVol) (l : ℝ) :
    AEMeasurable (excW f ρ l) unitVol :=
  ((placeCost_measurable.comp_aemeasurable ((h1_aemeas h).prodMk
    (hρ.aestronglyMeasurable.aemeasurable.const_mul l))).sub
      ((freeW_int h).aestronglyMeasurable.aemeasurable.const_mul _).ennreal_ofReal).const_mul _

theorem limW_aemeas (h : H1Density f) (c : ℝ) (hρ : Integrable ρ unitVol) :
    AEMeasurable (limW c f ρ) unitVol := by
  have h1 := (scoreW_int h).aestronglyMeasurable.aemeasurable
  exact ((h1.mul h1.sqrt).const_mul c).ennreal_ofReal.div
    (hρ.aestronglyMeasurable.aemeasurable.sqrt).ennreal_ofReal

/-- A mesh costs at least as much as free knots, at almost every point. -/
theorem free_le (h : H1Density f) (ρ : ℝ → ℝ) (l : ℝ) : ∀ᵐ x ∂unitVol,
    ENNReal.ofReal (sharpC * freeW f x) ≤ placeCost |deriv f x| (f x) (l * ρ x) := by
  filter_upwards [h1_ae h] with x hx
  have h1 := point_low (κ := 0) (M := 0) (A := 1) (abs_nonneg _) hx.1 hx.2 le_rfl le_rfl
    (fun r hr => by rw [zero_div]; exact sub_nonneg.2 (sharpC_le_phi hr)) one_pos (l * ρ x)
  simpa [freeW] using h1

/-- The cost is the constant for free knots plus the excess. -/
theorem risk_split (h : H1Density f) (ρ : ℝ → ℝ) (hl : 0 < l) :
    placeRisk f (deriv f) ρ l = ENNReal.ofReal (freeConst f) +
      ENNReal.ofReal (1/√l) * ∫⁻ x, excW f ρ l x ∂unitVol := by
  have hs := Real.sqrt_pos.2 hl
  have hi := (freeW_int h).const_mul sharpC
  have h0 : ∀ᵐ x ∂unitVol, 0 ≤ sharpC * freeW f x := (h1_ae h).mono fun x hx =>
    mul_nonneg sharpC_nonneg (Real.rpow_nonneg (mul_nonneg hx.1 (abs_nonneg _)) _)
  have h1 : ∫⁻ x, ENNReal.ofReal (sharpC * freeW f x) ∂unitVol = ENNReal.ofReal (freeConst f) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hi h0, integral_const_mul, freeConst_eq]
  rw [← h1, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_add_left'
    hi.aestronglyMeasurable.aemeasurable.ennreal_ofReal, placeRisk]
  refine lintegral_congr_ae ?_
  filter_upwards [free_le h ρ l] with x hx
  rw [excW, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), one_div_mul_cancel hs.ne',
    ENNReal.ofReal_one, one_mul, add_tsub_cancel_of_le hx]

/-- **Fatou.** A number below the integral of the limit is below √l times the excess. -/
theorem fatou_low (h : H1Density f) (hc : 0 < c)
    (hφ : Tendsto (fun r : ℝ => √r * (GridGeneral.phi r - sharpC)) atTop (𝓝 c)) (hρ : Alloc ρ)
    {B : ℝ≥0∞} (hB : B < ∫⁻ x, limW c f ρ x ∂unitVol) :
    ∀ᶠ l : ℝ in atTop, B ≤ ∫⁻ x, excW f ρ l x ∂unitVol := by
  by_contra hn
  obtain ⟨u, hu, h1⟩ := exists_seq_forall_of_frequently (not_eventually.1 hn)
  refine hB.not_ge ?_
  calc ∫⁻ x, limW c f ρ x ∂unitVol
      = ∫⁻ x, liminf (fun n => excW f ρ (u n) x) atTop ∂unitVol :=
        lintegral_congr_ae ((excW_tendsto h hc hφ hρ.nonneg).mono fun x hx =>
          (hx.comp hu).liminf_eq.symm)
    _ ≤ liminf (fun n => ∫⁻ x, excW f ρ (u n) x ∂unitVol) atTop :=
        lintegral_liminf_le' fun n => excW_aemeas h hρ.int (u n)
    _ ≤ liminf (fun _ : ℕ => B) atTop :=
        liminf_le_liminf (Eventually.of_forall fun n => (not_le.1 (h1 n)).le)
    _ = B := liminf_const B

/-- Young's inequality at one point, with the case of equality. -/
theorem limW_point {J x : ℝ} (hJ : 0 < J) (hc : 0 < c) (hw : 0 ≤ scoreW f x) (hr : 0 ≤ ρ x) :
    ENNReal.ofReal (c*(3/2)*√J*scoreW f x) ≤
      limW c f ρ x + ENNReal.ofReal (c/2*(J*√J)*ρ x) ∧
    (ENNReal.ofReal (c*(3/2)*√J*scoreW f x) =
      limW c f ρ x + ENNReal.ofReal (c/2*(J*√J)*ρ x) → ρ x = scoreW f x / J) := by
  have hsJ := Real.sqrt_pos.2 hJ
  rcases hw.eq_or_lt with hw | hw
  · have e : limW c f ρ x = 0 := by simp [limW, ← hw]
    rw [e, ← hw, mul_zero, ENNReal.ofReal_zero, zero_add, zero_div]
    refine ⟨zero_le, fun h => ?_⟩
    have h1 := ENNReal.ofReal_eq_zero.1 h.symm
    exact le_antisymm (nonpos_of_mul_nonpos_right h1 (by positivity)) hr
  have hsw := Real.sqrt_pos.2 hw
  rcases hr.eq_or_lt with hr | hr
  · have e : limW c f ρ x = ⊤ := by
      simp only [limW, ← hr]
      rw [Real.sqrt_zero, ENNReal.ofReal_zero, ENNReal.div_zero]
      exact (ENNReal.ofReal_pos.2 (by positivity)).ne'
    rw [e, top_add]
    exact ⟨le_top, fun h => absurd h ENNReal.ofReal_ne_top⟩
  have hsr := Real.sqrt_pos.2 hr
  rw [limW, ← ENNReal.ofReal_div_of_pos hsr, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  have e1 : c*(3/2)*√J*scoreW f x = c*(3/2*√J*(√(scoreW f x))^2) := by
    rw [Real.sq_sqrt hw.le]; ring
  have e2 : c*(scoreW f x*√(scoreW f x))/√(ρ x) + c/2*(J*√J)*ρ x =
      c*((√(scoreW f x))^3/√(ρ x) + (√J)^3/2*(√(ρ x))^2) := by
    rw [pow_succ (√(scoreW f x)), Real.sq_sqrt hw.le, pow_succ (√J), Real.sq_sqrt hJ.le,
      Real.sq_sqrt hr.le]; ring
  rw [e1, e2]
  refine ⟨ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (young hsw hsr hsJ) hc.le),
    fun h => ?_⟩
  rw [ENNReal.ofReal_eq_ofReal_iff (by positivity) (by positivity)] at h
  have h1 := young_eq hsw hsr hsJ (mul_left_cancel₀ hc.ne' h).symm
  have h2 := congrArg (· ^ 2) h1
  simp only [mul_pow, Real.sq_sqrt hw.le, Real.sq_sqrt hJ.le, Real.sq_sqrt hr.le] at h2
  rw [h2, mul_div_cancel_left₀ _ hJ.ne']

/-- **Strictness.** -/
theorem limit_strict (h : H1Density f) (hJ : 0 < scoreJ f) (hc : 0 < c) (hρ : Alloc ρ)
    (hd : ¬ ρ =ᵐ[unitVol] scoreDens f) :
    ENNReal.ofReal (c * (scoreJ f)^(3/2:ℝ)) < ∫⁻ x, limW c f ρ x ∂unitVol := by
  by_contra hn
  have hn := not_lt.1 hn
  refine hd ?_
  set J := scoreJ f
  have hsJ := Real.sqrt_pos.2 hJ
  have hP : AEMeasurable (fun x => ENNReal.ofReal (c/2*(J*√J)*ρ x)) unitVol :=
    (hρ.int.aestronglyMeasurable.aemeasurable.const_mul _).ennreal_ofReal
  have h1 : ∫⁻ x, ENNReal.ofReal (c/2*(J*√J)*ρ x) ∂unitVol = ENNReal.ofReal (c/2*(J*√J)) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hρ.int.const_mul _)
      (hρ.nonneg.mono fun x hx => mul_nonneg (by positivity) hx), integral_const_mul, hρ.mass,
      mul_one]
  have h2 : ∫⁻ x, ENNReal.ofReal (c*(3/2)*√J*scoreW f x) ∂unitVol =
      ENNReal.ofReal (c*(3/2)*√J*J) := by
    rw [← ofReal_integral_eq_lintegral_ofReal ((scoreW_int h).const_mul _)
      ((scoreW_nonneg h).mono fun x hx => mul_nonneg (by positivity) hx), integral_const_mul,
      ← scoreJ_eq]
  have h3 := ae_eq_of_ae_le_of_lintegral_le
    (f := fun x => ENNReal.ofReal (c*(3/2)*√J*scoreW f x))
    (g := fun x => limW c f ρ x + ENNReal.ofReal (c/2*(J*√J)*ρ x))
    (by filter_upwards [scoreW_nonneg h, hρ.nonneg] with x h4 h5
        exact (limW_point hJ hc h4 h5).1)
    (by rw [h2]; exact ENNReal.ofReal_ne_top) ((limW_aemeas h c hρ.int).add hP)
    (by rw [lintegral_add_right' _ hP, h1, h2]
        refine (add_le_add hn le_rfl).trans_eq ?_
        rw [rpow_three_half hJ.le, ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring)
  filter_upwards [h3, scoreW_nonneg h, hρ.nonneg] with x h4 h5 h6
  exact (limW_point hJ hc h5 h6).2 h4

/-- **A fixed density other than the score weight is strictly worse.** -/
theorem unique_low (h : H1Density f) (hJ : 0 < scoreJ f) (hc : 0 < c)
    (hφ : Tendsto (fun r : ℝ => √r * (GridGeneral.phi r - sharpC)) atTop (𝓝 c)) (hρ : Alloc ρ)
    (hd : ¬ ρ =ᵐ[unitVol] scoreDens f) : ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ l : ℝ in atTop,
      ENNReal.ofReal (freeConst f + (c * (scoreJ f)^(3/2:ℝ) + ε)/√l) ≤
        placeRisk f (deriv f) ρ l := by
  obtain ⟨B, hB1, hB2⟩ := exists_between (limit_strict h hJ hc hρ hd)
  have hBt : B ≠ ⊤ := hB2.ne_top
  have hB3 := (ENNReal.ofReal_lt_iff_lt_toReal (by positivity) hBt).1 hB1
  refine ⟨B.toReal - c * (scoreJ f)^(3/2:ℝ), sub_pos.2 hB3, ?_⟩
  filter_upwards [fatou_low h hc hφ hρ hB2, eventually_gt_atTop 0] with l h1 hl
  rw [risk_split h ρ hl, add_sub_cancel]
  refine ENNReal.ofReal_add_le.trans (add_le_add le_rfl ?_)
  rw [div_eq_mul_one_div, mul_comm, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hBt]
  exact mul_le_mul_right h1 _

end OracleCount.ScoreWeight
