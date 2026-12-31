import LossWeight.Budget

/-! # The oracle and the budget for the loss ∫ v (H - f)²

* `oracle_weighted`: n^(2/3) times the best loss tends to C ∫ v (f|f'|)^(2/3).
* `budget_weighted`: with at most l n^(1/3) bins the limit is the supremum over t ≥ 0 of
  ∫ v (f|f'|)^(2/3) P(t/(v f)) - l t.
* `chi_oracle`, `chi_budget`: for v = 1/f the limits are C Θ and sup (Θ P(t) - l t), with
  Θ = ∫ (f'^2/f)^(1/3).
* `chi_budget_value`, `chi_share`: the last limit is Θ E(l/Θ), and this is the least value of
  ∫ θ E(r) over all r ≥ 0 with ∫ θ r ≤ l. The constant r = l/Θ attains it.

Here f is any density in H¹[0,1] and v is continuous and positive on [0,1]. For v = 1/f the density
must be positive on [0,1]. Bins fixed before the data are in `Placed.lean` and `PlacedBest.lean`. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
noncomputable section
namespace OracleCount.LossWeight
open GeneralPilot SharpRisk AlmostSure Budget EdgePlaces ScoreWeight

variable {v f r : ℝ → ℝ} {l : ℝ}

/-- v outside [0,1] is constant. -/
def clipW (v : ℝ → ℝ) (x : ℝ) : ℝ := v (max 0 (min x 1))

theorem clipW_eq {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : clipW v x = v x := by
  rw [clipW, min_eq_left hx.2, max_eq_right hx.1]

theorem clipW_weight (hv : ContinuousOn v (Icc 0 1)) (hpos : ∀ x ∈ Icc (0:ℝ) 1, 0 < v x) :
    ∃ a b, Weight (clipW v) a b := by
  obtain ⟨y, hy, h1⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 (zero_le_one' ℝ)) hv
  obtain ⟨z, _, h2⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 (zero_le_one' ℝ)) hv
  exact ⟨v y, v z, hv.comp_continuous (by fun_prop) clip_mem, hpos y hy,
    fun x => h1 (clip_mem x), fun x => h2 (clip_mem x)⟩

theorem oracleW_clip (v f : ℝ → ℝ) {n : ℕ} (X : Fin n → ℝ) :
    oracleW (clipW v) f X = oracleW v f X :=
  congrArg iInf (funext fun B => lossW_congr (fun _ hx => clipW_eq hx) f X B.1)

theorem budgetW_clip (v f : ℝ → ℝ) {n : ℕ} (X : Fin n → ℝ) (K : ℕ) :
    budgetW (clipW v) f X K = budgetW v f X K :=
  congrArg iInf (funext fun B => lossW_congr (fun _ hx => clipW_eq hx) f X B.1)

theorem priceW_clip (v f : ℝ → ℝ) (t : ℝ) : priceW (clipW v) f t =
    ∫ x in (0:ℝ)..1, v x * ((f x * |deriv f x|)^(2/3:ℝ) * priceP (t / (v x * f x))) := by
  rw [priceW_eq]
  refine intervalIntegral.integral_congr fun x hx => ?_
  rw [uIcc_of_le zero_le_one] at hx
  simp only [clipW_eq hx]

theorem priceW_clip_zero (v f : ℝ → ℝ) : priceW (clipW v) f 0 =
    sharpC * ∫ x in (0:ℝ)..1, v x * (f x * |deriv f x|)^(2/3:ℝ) := by
  rw [priceW_clip, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun x _ => ?_
  simp only [zero_div, priceP_zero]; ring

/-- From bounds outside rare events to almost every sequence. -/
theorem ae_of_sure (h : H1Density f) {L : ∀ n : ℕ, (Fin n → ℝ) → ℝ} {G : ℝ}
    (hs : ∀ ε : ℝ, 0 < ε → Sure f fun n X => |(n:ℝ)^(2/3:ℝ) * L n X - G| ≤ ε) :
    ∀ᵐ ω ∂seqLaw f, Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * L n (first n ω)) atTop (𝓝 G) := by
  have h1 : ∀ᵐ ω ∂seqLaw f, ∀ k : ℕ, ∀ᶠ n : ℕ in atTop,
      |(n:ℝ)^(2/3:ℝ) * L n (first n ω) - G| ≤ 1/((k:ℝ)+1) :=
    ae_all_iff.2 fun k => (hs _ (by positivity)).ae h
  filter_upwards [h1] with ω hω
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  filter_upwards [hω k] with n hn
  rw [Real.dist_eq]; exact hn.trans_lt hk

/-- **The oracle for a weighted loss.** For every density f in H¹[0,1] and every v that is continuous
and positive on [0,1], the least value of n^(2/3) ∫ v (H - f)² over all histograms tends to
C ∫ v (f|f'|)^(2/3), in mean and almost surely. -/
theorem oracle_weighted (h : H1Density f) (hv : ContinuousOn v (Icc 0 1))
    (hpos : ∀ x ∈ Icc (0:ℝ) 1, 0 < v x) :
    Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, oracleW v f X ∂sampleLaw f n) atTop
      (𝓝 (sharpC * ∫ x in (0:ℝ)..1, v x * (f x * |deriv f x|)^(2/3:ℝ))) ∧
    ∀ᵐ ω ∂seqLaw f, Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * oracleW v f (first n ω)) atTop
      (𝓝 (sharpC * ∫ x in (0:ℝ)..1, v x * (f x * |deriv f x|)^(2/3:ℝ))) := by
  obtain ⟨a, b, hw⟩ := clipW_weight hv hpos
  have h1 := oracleW_tendsto hw h
  simp only [oracleW_clip, priceW_clip_zero] at h1
  exact ⟨h1.1, ae_of_sure h h1.2⟩

/-- **The weighted loss with at most l n^(1/3) bins**, in mean and almost surely. -/
theorem budget_weighted (h : H1Density f) (hv : ContinuousOn v (Icc 0 1))
    (hpos : ∀ x ∈ Icc (0:ℝ) 1, 0 < v x) (hl : 0 < l) :
    let G := ⨆ t : {t : ℝ // 0 ≤ t}, ((∫ x in (0:ℝ)..1,
      v x * ((f x * |deriv f x|)^(2/3:ℝ) * priceP (t / (v x * f x)))) - l * t)
    Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) *
      ∫ X, budgetW v f X ⌊l * (n:ℝ)^(1/3:ℝ)⌋₊ ∂sampleLaw f n) atTop (𝓝 G) ∧
    ∀ᵐ ω ∂seqLaw f, Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) *
      budgetW v f (first n ω) ⌊l * (n:ℝ)^(1/3:ℝ)⌋₊) atTop (𝓝 G) := by
  obtain ⟨a, b, hw⟩ := clipW_weight hv hpos
  have h1 := budgetW_tendsto hw h hl
  simp only [budgetW_clip, budgetGW, priceW_clip] at h1
  exact ⟨h1.1, ae_of_sure h (L := fun n X => budgetW v f X ⌊l * (n:ℝ)^(1/3:ℝ)⌋₊) h1.2⟩

/-! ### The weight 1/f -/

/-- The loss ∫ (H - f)²/f. -/
theorem lossW_chi (f : ℝ → ℝ) {n : ℕ} (X : Fin n → ℝ) (B : Bins) :
    lossW (fun x => 1 / f x) f X B = ∫ x in (0:ℝ)..1, (histogram X B x - f x)^2 / f x :=
  intervalIntegral.integral_congr fun _ _ => one_div_mul_eq_div _ _

theorem chi_cont (h : H1Density f) (hf : ∀ x ∈ Icc (0:ℝ) 1, 0 < f x) :
    ContinuousOn (fun x => 1 / f x) (Icc 0 1) :=
  continuousOn_const.div (h.dens.cont.continuousOn.congr fun _ hx => (ext_eq hx).symm)
    fun x hx => (hf x hx).ne'

/-- For v = 1/f each natural length has the same weight. -/
theorem chi_weight {x : ℝ} (hx : 0 < f x) :
    1 / f x * (f x * |deriv f x|)^(2/3:ℝ) = theta f x := by
  rw [theta, sq_abs, ← weight_div hx, mul_comm]

theorem theta_int (h : H1Density f) (hf : ∀ x ∈ Icc (0:ℝ) 1, 0 < f x) :
    Integrable (theta f) unitVol := by
  have h1 : IntegrableOn (fun x => (f x * |deriv f x|)^(2/3:ℝ)) (Icc 0 1) :=
    (integrableOn_Icc_iff_integrableOn_Ioc (by simp)).2 (freeW_int h)
  have h2 := (h1.continuousOn_mul (chi_cont h hf) isCompact_Icc).mono_set Ioc_subset_Icc_self
  refine Integrable.congr h2 ((ae_restrict_mem measurableSet_Ioc).mono fun x hx => ?_)
  exact chi_weight (hf x (Ioc_subset_Icc_self hx))

/-- Θ is positive if f is not uniform. -/
theorem theta_pos (h : H1Density f) (hf : ∀ x ∈ Icc (0:ℝ) 1, 0 < f x)
    (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) : 0 < ∫ x in (0:ℝ)..1, theta f x := by
  have h0 := theta_nonneg h
  rw [unit_integral]
  refine (integral_nonneg_of_ae h0).lt_of_ne' fun h1 => Tolerance.slope_ne h hne ?_
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae h0 (theta_int h hf)).1 h1,
    ae_restrict_mem measurableSet_Ioc] with x hx hx1
  have hp := hf x (Ioc_subset_Icc_self hx1)
  have h2 : |deriv f x|^2 / f x = 0 := by
    by_contra h3
    exact (Real.rpow_pos_of_pos ((div_nonneg (sq_nonneg _) hp.le).lt_of_ne' h3) _).ne' hx
  simpa [hp.ne'] using h2

/-- **The oracle for ∫ (H - f)²/f.** The limit is C ∫ (f'^2/f)^(1/3). -/
theorem chi_oracle (h : H1Density f) (hf : ∀ x ∈ Icc (0:ℝ) 1, 0 < f x) :
    Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, oracleW (fun x => 1 / f x) f X ∂sampleLaw f n)
      atTop (𝓝 (sharpC * ∫ x in (0:ℝ)..1, theta f x)) ∧
    ∀ᵐ ω ∂seqLaw f, Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) *
      oracleW (fun x => 1 / f x) f (first n ω)) atTop
        (𝓝 (sharpC * ∫ x in (0:ℝ)..1, theta f x)) := by
  have h1 := oracle_weighted h (chi_cont h hf) fun x hx => one_div_pos.2 (hf x hx)
  rwa [show (∫ x in (0:ℝ)..1, 1 / f x * (f x * |deriv f x|)^(2/3:ℝ)) =
    ∫ x in (0:ℝ)..1, theta f x from intervalIntegral.integral_congr fun x hx => by
      rw [uIcc_of_le zero_le_one] at hx
      exact chi_weight (hf x hx)] at h1

/-- **The loss ∫ (H - f)²/f with at most l n^(1/3) bins.** -/
theorem chi_budget (h : H1Density f) (hf : ∀ x ∈ Icc (0:ℝ) 1, 0 < f x) (hl : 0 < l) :
    let G := ⨆ t : {t : ℝ // 0 ≤ t}, ((∫ x in (0:ℝ)..1, theta f x) * priceP t - l * t)
    Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) *
      ∫ X, budgetW (fun x => 1 / f x) f X ⌊l * (n:ℝ)^(1/3:ℝ)⌋₊ ∂sampleLaw f n) atTop (𝓝 G) ∧
    ∀ᵐ ω ∂seqLaw f, Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) *
      budgetW (fun x => 1 / f x) f (first n ω) ⌊l * (n:ℝ)^(1/3:ℝ)⌋₊) atTop (𝓝 G) := by
  have h1 := budget_weighted h (chi_cont h hf) (fun x hx => one_div_pos.2 (hf x hx)) hl
  have h2 (t : ℝ) : ∫ x in (0:ℝ)..1, 1 / f x * ((f x * |deriv f x|)^(2/3:ℝ) *
      priceP (t / (1 / f x * f x))) = (∫ x in (0:ℝ)..1, theta f x) * priceP t := by
    rw [← intervalIntegral.integral_mul_const]
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le zero_le_one] at hx
    have hx := hf x hx
    rw [one_div_mul_cancel hx.ne', div_one, ← mul_assoc, chi_weight hx]
  simp only [h2] at h1
  exact h1

/-- The limit in `chi_budget` is Θ E(l/Θ). -/
theorem chi_budget_value {Θ : ℝ} (hΘ : 0 < Θ) (hl : 0 < l) :
    ENNReal.ofReal (⨆ t : {t : ℝ // 0 ≤ t}, (Θ * priceP t - l * t)) =
      ENNReal.ofReal Θ * freeE (l/Θ) := by
  have hP (t : ℝ) (ht : 0 ≤ t) : priceP t ≤ (6*t)^(2/3:ℝ)/4 + (1 + priceP 1) := by
    have h1 := priceP_nonneg zero_le_one
    have h2 : 0 ≤ (6*t)^(2/3:ℝ) := by positivity
    rcases le_total t 1 with h3 | h3
    · linarith [priceP_mono (mem_Ici.2 ht) (mem_Ici.2 zero_le_one) h3]
    · have h4 : (6*t)^(-(1/3):ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith)
        (by norm_num)
      linarith [priceP_le (zero_lt_one.trans_le h3)]
  have hb : BddAbove (range fun t : {t : ℝ // 0 ≤ t} => Θ * priceP t - l * t) := by
    refine ⟨Θ^3/(12*l^2) + Θ*(1 + priceP 1), forall_mem_range.2 fun ⟨t, ht⟩ => ?_⟩
    have h1 := mul_le_mul_of_nonneg_left (hP t ht) hΘ.le
    have h2 := main_le hΘ.le hl ht
    dsimp only
    linarith
  rw [Monotone.map_ciSup_of_continuousAt ENNReal.continuous_ofReal.continuousAt
    (fun _ _ => ENNReal.ofReal_le_ofReal) hb, freeE, conj, ENNReal.mul_iSup]
  refine iSup_congr fun t => ?_
  rw [← ENNReal.ofReal_mul hΘ.le]
  congr 1; field_simp

/-- **A constant number of bins per natural length is best.** Among all r ≥ 0 with ∫ θ r ≤ l, the
least value of ∫ θ E(r) is Θ E(l/Θ), and the constant r = l/Θ attains it. -/
theorem chi_share (h : H1Density f) (hf : ∀ x ∈ Icc (0:ℝ) 1, 0 < f x) (hl : 0 < l)
    (hΘ : 0 < ∫ x in (0:ℝ)..1, theta f x) :
    let Θ := ∫ x in (0:ℝ)..1, theta f x
    Share f l (fun _ => l/Θ) ∧
    ∫⁻ x, ENNReal.ofReal (theta f x) * freeE (l/Θ) ∂unitVol = ENNReal.ofReal Θ * freeE (l/Θ) ∧
    ∀ r, Share f l r → ENNReal.ofReal Θ * freeE (l/Θ) ≤
      ∫⁻ x, ENNReal.ofReal (theta f x) * freeE (r x) ∂unitVol := by
  intro Θ
  have hi := theta_int h hf
  have hΘ' : ∫ x, theta f x ∂unitVol = Θ := (unit_integral _).symm
  have hm : AEMeasurable (fun x => ENNReal.ofReal (theta f x)) unitVol :=
    hi.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  refine ⟨⟨ae_of_all _ fun _ => by positivity, hi.mul_const _, ?_⟩, ?_, fun r hr => ?_⟩
  · rw [integral_mul_const, hΘ', mul_div_cancel₀ _ hΘ.ne']
  · rw [lintegral_mul_const'' _ hm, ← ofReal_integral_eq_lintegral_ofReal hi (theta_nonneg h), hΘ']
  rw [freeE, conj, ENNReal.mul_iSup]
  refine iSup_le fun ⟨s, hs⟩ => ?_
  have hi2 : Integrable (fun x => theta f x * priceP s - s * (theta f x * r x)) unitVol :=
    (hi.mul_const _).sub (hr.int.const_mul s)
  have h1 : Θ * (priceP s - l/Θ*s) ≤
      ∫ x, (theta f x * priceP s - s * (theta f x * r x)) ∂unitVol := by
    rw [integral_sub (hi.mul_const _) (hr.int.const_mul s), integral_const_mul,
      integral_mul_const, hΘ', mul_sub, ← mul_assoc, mul_div_cancel₀ _ hΘ.ne']
    linarith [mul_le_mul_of_nonneg_left hr.mass hs]
  rw [← ENNReal.ofReal_mul hΘ.le]
  refine (ENNReal.ofReal_le_ofReal h1).trans (le_trans (ENNReal.ofReal_le_of_le_toReal (b :=
    ∫⁻ x, ENNReal.ofReal (theta f x * priceP s - s * (theta f x * r x)) ∂unitVol) ?_) ?_)
  · rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hi2]
    exact sub_le_self _ ENNReal.toReal_nonneg
  refine lintegral_mono_ae ?_
  filter_upwards [theta_nonneg h] with x h2
  rw [show theta f x * priceP s - s * (theta f x * r x) = theta f x * (priceP s - r x * s) by ring,
    ENNReal.ofReal_mul h2]
  gcongr
  exact le_iSup (fun s : {s : ℝ // 0 ≤ s} => ENNReal.ofReal (priceP s - r x * s)) ⟨s, hs⟩

end OracleCount.LossWeight
