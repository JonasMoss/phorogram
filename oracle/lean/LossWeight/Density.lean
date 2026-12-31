import LossWeight.Average

/-! # The integrand of the weighted limit

`dW` = v (f|g|)^(2/3) P(t/(v f)). Its integral is below every mesh (`mesh_geW`), and fine and long
meshes come close to it (`mesh_limitW`). -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
namespace OracleCount.LossWeight
open GeneralPilot SharpRisk Budget

variable {v v' f g : ℝ → ℝ} {a b a' b' t x : ℝ} {T k : ℕ}

/-- A weight w is the same as the slope √w p and the density w q at the same price. -/
theorem priceRisk_weight {w : ℝ} (hw : 0 < w) (t p q δ : ℝ) (m : ℕ) :
    w * priceRisk (t/w) p q δ m = priceRisk t (√w * p) (w*q) δ m := by
  rw [priceRisk, priceRisk, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun γ => ?_)
  dsimp only
  rw [← opt_smul _ hw.le]
  congr 1; ext i j
  simp only [modelCost, mul_pow, Real.sq_sqrt hw.le]
  field_simp

theorem dW_nonneg (hv : Weight v a b) (hD : Dens f g) (ht : 0 ≤ t) (x : ℝ) : 0 ≤ dW v f g t x :=
  mul_nonneg (hv.pos' x).le (priceD_nonneg hD (hv.div_nonneg ht x) x)

theorem dW_le (hv : Weight v a b) (hD : Dens f g) (ht : 0 ≤ t) (x : ℝ) :
    dW v f g t x ≤ b * (g x ^ 2 / 12 + f x + t/a) :=
  mul_le_mul (hv.le x) ((priceD_le hD (hv.div_nonneg ht x) x).trans
    (add_le_add le_rfl (hv.div_le ht x))) (priceD_nonneg hD (hv.div_nonneg ht x) x) hv.b_pos.le

theorem dW_aemeas (hv : Weight v a b) (hD : Dens f g) (ht : 0 ≤ t) :
    AEMeasurable (dW v f g t) unitVol := by
  have h := GridGeneral.dens_aemeas hD
  have hm := hv.cont.measurable.aemeasurable (μ := unitVol)
  exact hm.mul (((h.snd.mul h.fst).pow_const _).mul
    (priceP_measurable ((hm.const_div t).div h.snd)
      fun x => div_nonneg (hv.div_nonneg ht x) (hD.nonneg x)))

theorem dW_integrable (hv : Weight v a b) (hD : Dens f g) (ht : 0 ≤ t) :
    Integrable (dW v f g t) unitVol :=
  ((dens_major hD (t/a)).const_mul b).mono' (dW_aemeas hv hD ht).aestronglyMeasurable
    (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (dW_nonneg hv hD ht x)]; exact dW_le hv hD ht x)

theorem riskW_aemeas (hv : Weight v a b) (hD : Dens f g) (t δ : ℝ) (m : ℕ) :
    AEMeasurable (fun x => v x * priceRisk (t / v x) |g x| (f x) δ m) unitVol := by
  have h := GridGeneral.dens_aemeas hD
  have hm := hv.cont.measurable.aemeasurable (μ := unitVol)
  have h3 := (priceRisk_measurable t δ m).comp_aemeasurable
    ((hm.sqrt.mul h.fst).prodMk (hm.mul h.snd))
  refine h3.congr (ae_of_all _ fun x => ?_)
  exact (priceRisk_weight (hv.pos' x) t |g x| (f x) δ m).symm

theorem riskW_le (hv : Weight v a b) (hD : Dens f g) (ht : 0 ≤ t) (hk : 0 < k) (T : ℕ) (x : ℝ) :
    ‖v x * priceRisk (t / v x) |g x| (f x) (1/k) (T*k)‖ ≤ T * (b * (g x ^ 2 / 12 + f x + t/a)) := by
  have h1 := riskP_le hD (hv.div_nonneg ht x) hk T x
  have h0 : 0 ≤ g x ^ 2 / 12 + f x := add_nonneg (by positivity) (hD.nonneg x)
  have h2 := hv.div_le ht x
  have h3 := hv.div_nonneg ht x
  rw [norm_mul, Real.norm_of_nonneg (hv.pos' x).le]
  refine (mul_le_mul (hv.le x) h1 (norm_nonneg _) hv.b_pos.le).trans ?_
  rw [mul_left_comm]
  have := hv.b_pos
  gcongr

/-- Every mesh is above the constant. -/
theorem mesh_geW (hv : Weight v a b) (hD : Dens f g) (ht : 0 ≤ t) (hT : 0 < T) (hk : 0 < k) :
    ∫ x in (0:ℝ)..1, dW v f g t x ≤
      (∫ x in (0:ℝ)..1, v x * priceRisk (t / v x) |g x| (f x) (1/k) (T*k)) / T := by
  have hT' : (0:ℝ) < T := by exact_mod_cast hT
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  rw [le_div_iff₀ hT', unit_integral, unit_integral, ← integral_mul_const]
  refine integral_mono ((dW_integrable hv hD ht).mul_const _)
    ((((dens_major hD (t/a)).const_mul b).const_mul (T:ℝ)).mono'
      (riskW_aemeas hv hD t _ _).aestronglyMeasurable
      (ae_of_all _ (riskW_le hv hD ht hk T))) fun x => ?_
  have h := mul_le_mul_of_nonneg_left (priceRisk_ge (hv.div_nonneg ht x) (abs_nonneg (g x))
    (hD.nonneg x) (one_div_pos.mpr hk') (Nat.mul_pos hT hk)) (hv.pos' x).le
  refine le_of_eq_of_le ?_ h
  dsimp only [dW]
  rw [priceD]; push_cast; field_simp

/-- The limit of the mesh values as T = k grows. -/
theorem mesh_limitW (hv : Weight v a b) (hD : Dens f g) (ht : 0 ≤ t) :
    Tendsto (fun q : ℕ => (∫ x in (0:ℝ)..1, v x * priceRisk (t / v x) |g x| (f x) (1/q) (q*q)) / q)
      atTop (𝓝 (∫ x in (0:ℝ)..1, dW v f g t x)) := by
  simp_rw [unit_integral, ← integral_div]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun x => b * (g x ^ 2 / 12 + f x + t/a)) (Eventually.of_forall fun q =>
      ((riskW_aemeas hv hD t _ _).div_const _).aestronglyMeasurable) ?_
      ((dens_major hD _).const_mul b) ?_
  · filter_upwards [eventually_gt_atTop 0] with q hq
    refine ae_of_all _ fun x => ?_
    have hq' : (0:ℝ) < q := by exact_mod_cast hq
    rw [norm_div, Real.norm_of_nonneg hq'.le, div_le_iff₀ hq', mul_comm _ (q:ℝ)]
    exact riskW_le hv hD ht hq q x
  · filter_upwards [GridGeneral.level_one hD 0] with x hx
    simp only [mul_div_assoc]
    exact (priceRisk_tendsto (hv.div_nonneg ht x) (abs_nonneg _) (hD.nonneg x)
      fun h => by rw [hx h, abs_zero]).const_mul _

/-! ### As a function of the price and of the weight -/

theorem dW_mono (hv : Weight v a b) (hD : Dens f g) (x : ℝ) :
    MonotoneOn (fun t => dW v f g t x) (Ici 0) := fun _ hs _ ht h =>
  mul_le_mul_of_nonneg_left (priceD_mono hD x (hv.div_nonneg hs x) (hv.div_nonneg ht x)
    (div_le_div_of_nonneg_right h (hv.pos' x).le)) (hv.pos' x).le

theorem dW_concave (hv : Weight v a b) (hD : Dens f g) (x : ℝ) :
    ConcaveOn ℝ (Ici 0) (fun t => dW v f g t x) := by
  refine ⟨convex_Ici 0, fun s hs t ht p q hp hq h => ?_⟩
  have h1 := (priceD_concave hD x).2 (hv.div_nonneg hs x) (hv.div_nonneg ht x) hp hq h
  have h2 := mul_le_mul_of_nonneg_left h1 (hv.pos' x).le
  simp only [smul_eq_mul, dW] at h2 ⊢
  rw [show (p*s + q*t) / v x = p * (s / v x) + q * (t / v x) by ring]
  linarith

theorem dW_cont (hv : Weight v a b) (hD : Dens f g) (x : ℝ) :
    ContinuousOn (fun t => dW v f g t x) (Ici 0) :=
  continuousOn_const.mul ((priceD_cont hD x).comp (continuousOn_id.div_const _)
    fun _ ht => hv.div_nonneg ht x)

/-- A larger weight has a larger value: w φ(t/w) is increasing in w for concave φ ≥ 0. -/
theorem weight_mono {φ : ℝ → ℝ} (hφ : ConcaveOn ℝ (Ici 0) φ) (h0 : 0 ≤ φ 0) (ht : 0 ≤ t)
    {w w' : ℝ} (hw : 0 < w) (h : w ≤ w') : w * φ (t/w) ≤ w' * φ (t/w') := by
  have hw' := hw.trans_le h
  have h1 := hφ.2 (div_nonneg ht hw.le : (0:ℝ) ≤ t/w) (le_refl (0:ℝ))
    (div_nonneg hw.le hw'.le) (sub_nonneg.2 ((div_le_one hw').2 h)) (by ring)
  simp only [smul_eq_mul, mul_zero, add_zero] at h1
  rw [show w/w' * (t/w) = t/w' by field_simp] at h1
  have h2 : 0 ≤ (1 - w/w') * φ 0 := mul_nonneg (sub_nonneg.2 ((div_le_one hw').2 h)) h0
  have h3 := mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right h2).trans h1) hw'.le
  rwa [← mul_assoc, mul_div_cancel₀ _ hw'.ne'] at h3

theorem dW_weight (hv : Weight v a b) (hD : Dens f g) (ht : 0 ≤ t) (h : v x ≤ v' x) :
    dW v f g t x ≤ dW v' f g t x :=
  weight_mono (priceD_concave hD x) (priceD_nonneg hD le_rfl x) ht (hv.pos' x) h

theorem dW_smul {c : ℝ} (_hc : 0 < c) (v f g : ℝ → ℝ) (t x : ℝ) :
    dW (fun y => c * v y) f g t x = c * dW v f g (t/c) x := by
  simp only [dW, div_div, mul_assoc]

/-! ### The integral -/

/-- G*(t) for the weight v. -/
def priceW (v f : ℝ → ℝ) (t : ℝ) : ℝ := ∫ x, dW v (ext f) (slopeOf f) t x ∂unitVol

/-- Written out: ∫ v (f|f'|)^(2/3) P(t/(v f)). -/
theorem priceW_eq (v f : ℝ → ℝ) (t : ℝ) : priceW v f t =
    ∫ x in (0:ℝ)..1, v x * ((f x * |deriv f x|)^(2/3:ℝ) * priceP (t / (v x * f x))) := by
  rw [priceW, ← unit_integral]
  refine intervalIntegral.integral_congr_ae (ae_of_all _ fun x hx => ?_)
  rw [uIoc_of_le zero_le_one] at hx
  simp only [dW, priceD, slopeOf, ext_eq (Ioc_subset_Icc_self hx), indicator_of_mem hx, div_div]

variable {l : ℝ}

theorem priceW_nonneg (hv : Weight v a b) (h : H1Density f) (ht : 0 ≤ t) : 0 ≤ priceW v f t :=
  integral_nonneg (dW_nonneg hv h.dens ht)

theorem priceW_concave (hv : Weight v a b) (h : H1Density f) :
    ConcaveOn ℝ (Ici 0) (priceW v f) := by
  refine ⟨convex_Ici 0, fun s hs t ht p q hp hq hpq => ?_⟩
  have hi := dW_integrable hv h.dens (t := s) hs
  have hj := dW_integrable hv h.dens (t := t) ht
  have h0 : (0:ℝ) ≤ p*s + q*t := add_nonneg (mul_nonneg hp hs) (mul_nonneg hq ht)
  simp only [priceW, smul_eq_mul]
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add (hi.const_mul p) (hj.const_mul q)]
  exact integral_mono ((hi.const_mul p).add (hj.const_mul q)) (dW_integrable hv h.dens h0)
    fun x => (dW_concave hv h.dens x).2 hs ht hp hq hpq

theorem priceW_cont (hv : Weight v a b) (h : H1Density f) :
    ContinuousOn (priceW v f) (Ici 0) := by
  intro s hs
  refine tendsto_integral_filter_of_dominated_convergence
    (fun x => dW v (ext f) (slopeOf f) (s+1) x) ?_ ?_
    (dW_integrable hv h.dens (add_nonneg hs zero_le_one)) ?_
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact (dW_integrable hv h.dens ht).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds (lt_add_one s))]
      with t ht hts
    refine ae_of_all _ fun x => ?_
    rw [Real.norm_of_nonneg (dW_nonneg hv h.dens ht x)]
    exact dW_mono hv h.dens x ht (add_nonneg hs zero_le_one : (0:ℝ) ≤ s+1) (le_of_lt hts)
  · exact ae_of_all _ fun x => dW_cont hv h.dens x s hs

theorem priceW_weight (hv : Weight v a b) (hv' : Weight v' a' b') (h : H1Density f) (ht : 0 ≤ t)
    (hle : ∀ x, v x ≤ v' x) : priceW v f t ≤ priceW v' f t :=
  integral_mono (dW_integrable hv h.dens ht) (dW_integrable hv' h.dens ht)
    fun x => dW_weight hv h.dens ht (hle x)

theorem priceW_smul {c : ℝ} (hc : 0 < c) (v f : ℝ → ℝ) (t : ℝ) :
    priceW (fun y => c * v y) f t = c * priceW v f (t/c) := by
  simp only [priceW, dW_smul hc, integral_const_mul]

theorem priceW_one (f : ℝ → ℝ) (t : ℝ) : priceW (fun _ => 1) f t = priceG f t := by
  rw [priceG_unit, priceW]; simp only [dW, div_one, one_mul]

theorem Weight.const {c : ℝ} (hc : 0 < c) : Weight (fun _ => c) c c :=
  ⟨continuous_const, hc, fun _ => le_rfl, fun _ => le_rfl⟩

theorem priceW_le (hv : Weight v a b) (h : H1Density f) (ht : 0 ≤ t) :
    priceW v f t ≤ b * priceG f (t/b) := by
  refine (priceW_weight hv (Weight.const hv.b_pos) h ht hv.le).trans_eq ?_
  have := priceW_smul hv.b_pos (fun _ => 1) f t
  simp only [mul_one] at this
  rw [this, priceW_one]

/-! ### The maximizer -/

theorem priceW_line (hv : Weight v a b) (h : H1Density f) (hl : 0 < l) (ht : 0 ≤ t) :
    priceW v f t - l*t ≤ b * budgetG f l := by
  have h1 := mul_le_mul_of_nonneg_left (budgetG_ge h hl (div_nonneg ht hv.b_pos.le)) hv.b_pos.le
  have h2 := priceW_le hv h ht
  rw [mul_sub, mul_left_comm, mul_div_cancel₀ _ hv.b_pos.ne'] at h1
  linarith

/-- G*(t) - l t has a maximum on [0,∞). -/
theorem priceW_max (hv : Weight v a b) (h : H1Density f) (hl : 0 < l) : ∃ t₀, 0 ≤ t₀ ∧
    ∀ t, 0 ≤ t → priceW v f t - l*t ≤ priceW v f t₀ - l*t₀ := by
  set C := b * budgetG f (l/2)
  have h0 := priceW_nonneg hv h le_rfl
  have h1 (t : ℝ) (ht : 0 ≤ t) : priceW v f t - l*t ≤ C - l/2*t := by
    linarith [priceW_line hv h (half_pos hl) ht]
  have hC : 0 ≤ C := by have := h1 0 le_rfl; simp only [mul_zero, sub_zero] at this; linarith
  have hR : 0 ≤ 2*C/l := by positivity
  obtain ⟨t₀, ht₀, hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hR)
    (((priceW_cont hv h).sub (continuousOn_const.mul continuousOn_id)).mono Icc_subset_Ici_self :
      ContinuousOn (fun t => priceW v f t - l*t) (Icc 0 (2*C/l)))
  refine ⟨t₀, ht₀.1, fun t ht => ?_⟩
  rcases le_total t (2*C/l) with h2 | h2
  · exact hm ⟨ht, h2⟩
  · have h3 : priceW v f 0 - l*0 ≤ priceW v f t₀ - l*t₀ := hm ⟨le_rfl, hR⟩
    have h4 : C ≤ l/2*t := by
      rw [div_le_iff₀ hl] at h2; linarith
    linarith [h1 t ht]

/-- G(l) for the weight v: the largest value of G*(t) - l t. -/
def budgetGW (v f : ℝ → ℝ) (l : ℝ) : ℝ := ⨆ t : {t : ℝ // 0 ≤ t}, (priceW v f t - l * t)

theorem budgetGW_ge (hv : Weight v a b) (h : H1Density f) (hl : 0 < l) (ht : 0 ≤ t) :
    priceW v f t - l*t ≤ budgetGW v f l :=
  le_ciSup (f := fun t : {t : ℝ // 0 ≤ t} => priceW v f t - l * t)
    ⟨_, forall_mem_range.2 fun t => priceW_line hv h hl t.2⟩ ⟨t, ht⟩

theorem budgetGW_eq {t₀ : ℝ} (h0 : 0 ≤ t₀)
    (hm : ∀ t, 0 ≤ t → priceW v f t - l*t ≤ priceW v f t₀ - l*t₀) :
    budgetGW v f l = priceW v f t₀ - l*t₀ :=
  le_antisymm (ciSup_le fun t => hm t.1 t.2)
    (le_ciSup (f := fun t : {t : ℝ // 0 ≤ t} => priceW v f t - l*t)
      ⟨_, forall_mem_range.2 fun t => hm t.1 t.2⟩ ⟨t₀, h0⟩)

theorem budgetGW_nonneg (hv : Weight v a b) (h : H1Density f) (hl : 0 < l) :
    0 ≤ budgetGW v f l := by
  have h1 := budgetGW_ge hv h hl le_rfl
  have h2 := priceW_nonneg hv h le_rfl
  simp only [mul_zero, sub_zero] at h1
  linarith

theorem budgetGW_weight (hv : Weight v a b) (hv' : Weight v' a' b') (h : H1Density f) (hl : 0 < l)
    (hle : ∀ x, v x ≤ v' x) : budgetGW v f l ≤ budgetGW v' f l :=
  ciSup_le fun t => le_trans (sub_le_sub_right (priceW_weight hv hv' h t.2 hle) _)
    (budgetGW_ge hv' h hl t.2)

theorem budgetGW_smul (hv : Weight v a b) (h : H1Density f) (hl : 0 < l) {c : ℝ} (hc : 0 < c) :
    budgetGW (fun y => c * v y) f l ≤ c * budgetGW v f l := by
  refine ciSup_le fun t => ?_
  have h1 := mul_le_mul_of_nonneg_left (budgetGW_ge hv h hl (div_nonneg t.2 hc.le)) hc.le
  rw [mul_sub, mul_left_comm, mul_div_cancel₀ _ hc.ne'] at h1
  rwa [priceW_smul hc]

theorem budgetGW_convex (hv : Weight v a b) (h : H1Density f) :
    ConvexOn ℝ (Ioi 0) (budgetGW v f) := by
  refine ⟨convex_Ioi 0, fun p hp q hq r s hr hs hrs => ciSup_le fun t => ?_⟩
  have h1 := mul_le_mul_of_nonneg_left (budgetGW_ge hv h hp t.2) hr
  have h2 := mul_le_mul_of_nonneg_left (budgetGW_ge hv h hq t.2) hs
  simp only [smul_eq_mul]
  have h3 : priceW v f t - (r*p + s*q)*t =
      r*(priceW v f t - p*t) + s*(priceW v f t - q*t) := by
    linear_combination (-priceW v f t) * hrs
  linarith

theorem budgetGW_cont (hv : Weight v a b) (h : H1Density f) :
    ContinuousOn (budgetGW v f) (Ioi 0) := (budgetGW_convex hv h).continuousOn isOpen_Ioi

end OracleCount.LossWeight
