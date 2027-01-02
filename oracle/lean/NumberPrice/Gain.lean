import NumberPrice.Main
import BestCount.Main
import BestWidth.Hindsight

/-! # At small widths the prices lose to equal bins by any factor

The loss at every price is at least that of the best number of bins with the truth known, and that is of
larger order than the least width when the least width is small. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
namespace OracleCount.NumberPrice
open BinNumber FrequencyRule SharpRisk GeneralPilot Penalised Penalised.Local CountCurve

/-- A bound for the loss of the best number of bins bounds the change of the score in the weight of the loss. -/
theorem tilt_of_count {d B : ℝ} (hd : 0 < d) (hB : 0 ≤ B)
    (h : ∀ᶠ L : ℝ in atTop, wiener.real {W | BestCount.countRisk d L W < B*L} ≤ 1/2)
    (p : ℝ) {q : ℝ} (hq : q ≤ 0) (hq' : -(1/2) ≤ q) :
    H (d^(3/2:ℝ)) p q - H (d^(3/2:ℝ)) p 0 ≤ q*(B/2*d) := by
  set θ := d^(3/2:ℝ)
  have q0 : |q| ≤ 1/2 := abs_le.mpr ⟨hq', by linarith⟩
  have z0 : |(0:ℝ)| ≤ 1/2 := by norm_num
  have lim := (mean_limit_signed (θ := θ) p q0).sub (mean_limit_signed (θ := θ) p z0)
  refine le_of_tendsto lim ?_
  have hL : Tendsto (fun n : ℕ => (n:ℝ)*d) atTop atTop := tendsto_natCast_atTop_atTop.atTop_mul_const hd
  filter_upwards [hL.eventually h, eventually_ge_atTop 1] with n hn n1
  have n0 : (0:ℝ) < n := by exact_mod_cast n1
  set L := (n:ℝ)*d
  have L0 : 0 < L := mul_pos n0 hd
  set S : Set Path := {W | BestCount.countRisk d L W < B*L}
  let T := toMeasurable wiener S
  have mT : MeasurableSet T := measurableSet_toMeasurable _ _
  have hT : wiener.real T ≤ 1/2 := by rw [measureReal_def, measure_toMeasurable]; exact hn
  -- one path
  have key (W : Path) : value θ p q n (BestWidth.dil d W) - value θ p 0 n (BestWidth.dil d W) ≤
      q*(B*L)*Tᶜ.indicator (fun _ => (1:ℝ)) W := by
    obtain ⟨k, hk, ek⟩ := attained θ p 0 n (BestWidth.dil d W)
    obtain ⟨g1, g2⟩ := BestWidth.Tiles.wide 1 hd W p 0 hk le_rfl
    have g3 := (BestWidth.Tiles.wide 1 hd W p q hk le_rfl).2
    rw [mul_one] at g2 g3
    rw [mul_zero, mul_comm d] at g1
    have up := value_le θ p q (BestWidth.dil d W) hk
    rw [BestWidth.total_q] at g3
    set l := k.map (BestWidth.scaleBin d)
    have e1 : value θ p q n (BestWidth.dil d W) - value θ p 0 n (BestWidth.dil d W) ≤
        q*total (risk W 1) l := by linarith
    have r0 : 0 ≤ total (risk W 1) l := BestCount.risk_nonneg' hd g1
    refine e1.trans ?_
    by_cases hW : W ∈ T
    · rw [indicator_of_notMem (by simpa using hW), mul_zero]
      exact mul_nonpos_of_nonpos_of_nonneg hq r0
    · rw [indicator_of_mem (mem_compl hW), mul_one]
      have hWS : B*L ≤ BestCount.countRisk d L W := not_lt.mp fun hlt =>
        hW (subset_toMeasurable wiener S hlt)
      have best : BestCount.IsBest d L l.length W l := by
        refine ⟨g1, rfl, fun j hj hlen => ?_⟩
        obtain ⟨i, h1, rfl⟩ := hj.tiles hd
        rw [zero_div, mul_div_cancel_right₀ _ hd.ne'] at h1
        have h2 := (BestWidth.Tiles.wide 1 hd W p 0 h1 le_rfl).2
        rw [mul_one] at h2
        have h3 := value_le θ p 0 (BestWidth.dil d W) h1
        have h4 := BestCount.price W p l
        have h5 := BestCount.price W p (i.map (BestWidth.scaleBin d))
        rw [hlen] at h5
        linarith
      exact mul_le_mul_of_nonpos_left (hWS.trans (BestCount.countRisk_le hd best)) hq
  -- the mean
  have mp := BestWidth.dil_law hd
  have i1 := mp.integrable_comp_of_integrable (value_int_signed (θ := θ) p q0 n)
  have i2 := mp.integrable_comp_of_integrable (value_int_signed (θ := θ) p z0 n)
  have e (r : ℝ) : ∫ W, value θ p r n (BestWidth.dil d W) ∂wiener = mean θ p r n := by
    have := integral_map mp.measurable.aemeasurable
      ((value_measurable θ p r n).aestronglyMeasurable (μ := wiener.map (BestWidth.dil d)))
    rw [mp.map_eq] at this
    exact this.symm
  have hint := integral_mono (i1.sub i2)
    (((integrable_const (1:ℝ)).indicator mT.compl).const_mul (q*(B*L))) key
  rw [integral_sub' i1 i2] at hint
  simp only [Function.comp_apply] at hint
  rw [e, e, integral_const_mul, integral_indicator_const _ mT.compl, smul_eq_mul, mul_one,
    probReal_compl_eq_one_sub mT] at hint
  have h1 : q*(B*L)*(1 - wiener.real T) ≤ q*(B*L)*(1/2) :=
    mul_le_mul_of_nonpos_left (by linarith) (mul_nonpos_of_nonpos_of_nonneg hq (by positivity))
  rw [← sub_div, div_le_iff₀ n0]
  calc _ ≤ q*(B*L)*(1/2) := hint.trans h1
    _ = _ := by simp only [L]; ring

/-- For small least widths d the loss per unit of length exceeds every constant, at all prices. -/
theorem tilt_small (M : ℝ) : ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ p q : ℝ, q ≤ 0 → -(1/2) ≤ q →
    H (d^(3/2:ℝ)) p q - H (d^(3/2:ℝ)) p 0 ≤ q*(M*d) := by
  have hΛ : Tendsto (fun d : ℝ => (2*Real.log (1/d))^(2/3:ℝ)) (𝓝[>] 0) atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp BestCount.logs_tendsto
  filter_upwards [BestCount.best_count (show (0:ℝ) < 1/24 by norm_num),
    hΛ.eventually_ge_atTop (48*|M| + 1), self_mem_nhdsWithin] with d h1 h2 hd p q hq hq'
  have hd : 0 < d := hd
  set Λ := (2*Real.log (1/d))^(2/3:ℝ)
  have Λ0 : 0 < Λ := by linarith [abs_nonneg M]
  have six : (1:ℝ) ≤ 6^(2/3:ℝ) := Real.one_le_rpow (by norm_num) (by norm_num)
  have main := tilt_of_count hd (B := Λ/24) (by positivity) ?_ p hq hq'
  · refine main.trans (mul_le_mul_of_nonpos_left ?_ hq)
    have : M ≤ Λ/24/2 := by linarith [le_abs_self M]
    gcongr
  · filter_upwards [h1, eventually_gt_atTop 0] with L hL L0
    have : wiener.real {W | (1:ℝ)/24 ≤ |BestCount.countRisk d L W/(Λ*L) - 6^(2/3:ℝ)/12|} ≤ 1/24 := by
      rw [measureReal_def]
      exact ENNReal.toReal_le_of_le_ofReal (by norm_num) hL
    refine (measureReal_mono fun W hW => ?_).trans (this.trans (by norm_num))
    have hW : BestCount.countRisk d L W < Λ/24*L := hW
    have : BestCount.countRisk d L W/(Λ*L) < 1/24 := by
      rw [div_lt_iff₀ (by positivity)]; linarith
    change (1:ℝ)/24 ≤ |BestCount.countRisk d L W/(Λ*L) - 6^(2/3:ℝ)/12|
    rw [abs_sub_comm]
    exact le_trans (by linarith) (le_abs_self _)

/-- The change is never positive for q ≤ 0, at any slope. -/
theorem tilt_nonpos (θ p : ℝ) {q : ℝ} (hq : q ≤ 0) (hq' : -(1/2) ≤ q) : H θ p q - H θ p 0 ≤ 0 := by
  have q0 : |q| ≤ 1/2 := abs_le.mpr ⟨hq', by linarith⟩
  refine le_of_tendsto ((mean_limit_signed (θ := θ) p q0).sub
    (mean_limit_signed (θ := θ) p (q := 0) (by norm_num))) (Eventually.of_forall fun n => ?_)
  rw [← sub_div]
  refine div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ?_) (Nat.cast_nonneg n)
  refine integral_mono (value_int_signed (θ := θ) p q0 n)
    (value_int_signed (θ := θ) p (q := 0) (by norm_num) n) fun W => ?_
  obtain ⟨k, hk, ek⟩ := attained θ p 0 n W
  refine (value_le θ p q W hk).trans ?_
  rw [ek]
  have h1 : total (cost W θ p q) k = total (cost W θ p 0) k + q*total (risk W θ) k := by
    clear hk ek
    induction k with
    | nil => simp [total]
    | cons e l ih =>
      simp only [total, List.map_cons, List.sum_cons] at ih ⊢
      rw [ih]; unfold cost risk; ring
  have h2 := mul_nonpos_of_nonpos_of_nonneg hq (hk.risk_nonneg W θ)
  linarith

theorem H_abs (θ p : ℝ) {q : ℝ} (hq : |q| ≤ 1/2) : H |θ| p q = H θ p q := by
  rcases abs_choice θ with h | h <;> rw [h]
  simp only [H, mean_neg θ hq]

theorem exists_slope {f : ℝ → ℝ} (h : FactorFour.Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) :
    ∃ x ∈ Ioo (0:ℝ) 1, der f x ≠ 0 := by
  by_contra! hno
  have h0 : ∀ x ∈ Icc (0:ℝ) 1, der f x = 0 := by
    have hcl : IsClosed {x | der f x = 0} := isClosed_eq (der_cont h) continuous_const
    have := hcl.closure_subset_iff.mpr (show Ioo (0:ℝ) 1 ⊆ {x | der f x = 0} from hno)
    rwa [closure_Ioo zero_ne_one] at this
  have h1 : ∀ x ∈ Icc (0:ℝ) 1, f x = f 0 :=
    constant_of_derivWithin_zero (h.smooth.differentiableOn (by norm_num)) fun x hx => by
      have := h0 x ⟨hx.1, hx.2.le⟩
      rwa [der, clip_eq ⟨hx.1, hx.2.le⟩] at this
  have h2 := h.mass
  rw [intervalIntegral.integral_congr (g := fun _ => f 0) fun x hx => h1 x (by
    rwa [uIcc_of_le zero_le_one] at hx)] at h2
  simp only [intervalIntegral.integral_const, sub_zero, one_smul] at h2
  obtain ⟨x, hx, hx'⟩ := hne
  exact hx' ((h1 x hx).trans h2)

/-- A stretch on which the density is not flat. -/
theorem steep_part {f : ℝ → ℝ} (h : FactorFour.Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) :
    ∃ a b l u : ℝ, 0 ≤ a ∧ a < b ∧ b ≤ 1 ∧ 0 < l ∧
      ∀ y ∈ Icc a b, l ≤ (|der f y|/√(ext f y))^(2/3:ℝ) ∧ (|der f y|/√(ext f y))^(2/3:ℝ) ≤ u := by
  obtain ⟨m, M, Θ, P⟩ := exists_profile h 1
  have hpos (y : ℝ) : 0 < ext f y := P.pos.trans_le (P.low y)
  have hc : Continuous fun y => (|der f y|/√(ext f y))^(2/3:ℝ) :=
    ((der_cont h).abs.div (Real.continuous_sqrt.comp P.height_cont)
      fun y => (Real.sqrt_pos.mpr (hpos y)).ne').rpow_const fun y => Or.inr (by norm_num)
  obtain ⟨x, hx, hx0⟩ : ∃ x ∈ Ioo (0:ℝ) 1, der f x ≠ 0 := exists_slope h hne
  have g0 : 0 < (|der f x|/√(ext f x))^(2/3:ℝ) :=
    Real.rpow_pos_of_pos (div_pos (abs_pos.mpr hx0) (Real.sqrt_pos.mpr (hpos x))) _
  obtain ⟨r, hr, H⟩ := Metric.continuousAt_iff.mp hc.continuousAt _ (half_pos g0)
  refine ⟨x, min 1 (x + r/2), _, 3/2*(|der f x|/√(ext f x))^(2/3:ℝ), hx.1.le,
    lt_min hx.2 (by linarith), min_le_left _ _, half_pos g0, fun y hy => ?_⟩
  have h1 := hy.2.trans (min_le_right _ _)
  have h2 := H (x := y) (by rw [Real.dist_eq, abs_of_nonneg (by linarith [hy.1])]; linarith)
  rw [Real.dist_eq, abs_lt] at h2
  constructor <;> linarith [h2.1, h2.2]

/-- **At every price the loss is large compared with c**, when c is small. -/
theorem price_gain {f : ℝ → ℝ} (h : FactorFour.Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) (M : ℝ) :
    ∀ᶠ c : ℝ in 𝓝[>] 0, ∀ p, M*c ≤ priceLoss f c p := by
  obtain ⟨a, b, l, u, ha, hab, hb, hl, hG⟩ := steep_part h hne
  obtain ⟨m, _, _, P1⟩ := exists_profile h 1
  have hm := P1.pos
  let K := |M|/(l*m*(b - a))
  have hba : 0 < b - a := sub_pos.mpr hab
  have hK : 0 ≤ K := by positivity
  have hu : 0 < u := hl.trans_le ((hG a ⟨le_rfl, hab.le⟩).1.trans (hG a ⟨le_rfl, hab.le⟩).2)
  obtain ⟨δ, hδ, Hδ⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (tilt_small K)
  have hδ : 0 < δ := hδ
  filter_upwards [Ioo_mem_nhdsGT (div_pos hδ hu)] with c hc p
  have c0 : 0 < c := hc.1
  have c1 : c*u < δ := (lt_div_iff₀ hu).mp hc.2
  obtain ⟨m₂, M₂, Θ, P⟩ := exists_profile h c
  have pt (y : ℝ) (hy : y ∈ Icc a b) (r q : ℝ) (hq : q ≤ 0) (hq' : -(1/2) ≤ q) :
      H (sl f c y) r q - H (sl f c y) r 0 ≤ q*(K*(c*l)) := by
    set G := (|der f y|/√(ext f y))^(2/3:ℝ)
    have h1 := (hG y hy).1
    have h2 := (hG y hy).2
    have Fy : 0 < ext f y := hm.trans_le (P1.low y)
    have e : (c*G)^(3/2:ℝ) = |sl f c y| := by
      have e1 : c^(3/2:ℝ) = √(c^3) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul c0.le]; norm_num
      rw [Real.mul_rpow c0.le (by positivity), ← Real.rpow_mul (by positivity), e1, sl, abs_mul,
        abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_div (by positivity)]
      norm_num; ring
    have h3 := Hδ (show c*G ∈ Ioo 0 δ from ⟨mul_pos c0 (hl.trans_le h1),
      (mul_le_mul_of_nonneg_left h2 c0.le).trans_lt c1⟩) r q hq hq'
    rw [e, H_abs _ _ (abs_le.mpr ⟨hq', by linarith⟩), H_abs _ _ (by norm_num)] at h3
    exact h3.trans (mul_le_mul_of_nonpos_left (by gcongr) hq)
  -- integrate
  have big (q : ℝ) (hq : q ≤ 0) (hq' : -(1/2) ≤ q) :
      CountCurve.curve (sl f c) (ext f) p q - CountCurve.curve (sl f c) (ext f) p 0 ≤ q*(M*c) := by
    have q0 : |q| ≤ 1/2 := abs_le.mpr ⟨hq', by linarith⟩
    have i1 := P.H_int p q0
    have i2 := P.H_int p (q := 0) (by norm_num)
    have i := i1.sub i2
    have neg (y : ℝ) : ext f y*H (sl f c y) (p/ext f y) q - ext f y*H (sl f c y) (p/ext f y) 0 ≤ 0 := by
      rw [← mul_sub]
      exact mul_nonpos_of_nonneg_of_nonpos (hm.le.trans (P1.low y)) (tilt_nonpos _ _ hq hq')
    have sub1 : uIcc a b ⊆ uIcc 0 1 := by
      rw [uIcc_of_le hab.le, uIcc_of_le zero_le_one]; exact Icc_subset_Icc ha hb
    have j1 := i.mono_set (uIcc_subset_uIcc (a₁ := 0) (b₁ := a) (a₂ := 0) (b₂ := 1)
      (by simp) (by rw [uIcc_of_le zero_le_one]; exact ⟨ha, hab.le.trans hb⟩))
    have j2 := i.mono_set sub1
    have j3 := i.mono_set (uIcc_subset_uIcc (a₁ := b) (b₁ := 1) (a₂ := 0) (b₂ := 1)
      (by rw [uIcc_of_le zero_le_one]; exact ⟨ha.trans hab.le, hb⟩) (by simp))
    have k1 := intervalIntegral.integral_mono_on ha j1 (intervalIntegrable_const (c := (0:ℝ))) fun y _ => neg y
    have k3 := intervalIntegral.integral_mono_on hb j3 (intervalIntegrable_const (c := (0:ℝ))) fun y _ => neg y
    have k2 := intervalIntegral.integral_mono_on hab.le j2
      (intervalIntegrable_const (c := m*(q*(K*(c*l))))) fun y hy => by
        have h1 := pt y hy (p/ext f y) q hq hq'
        change ext f y*_ - ext f y*_ ≤ _
        rw [← mul_sub]
        refine (mul_le_mul_of_nonneg_left h1 (hm.le.trans (P1.low y))).trans ?_
        exact mul_le_mul_of_nonpos_right (P1.low y) (mul_nonpos_of_nonpos_of_nonneg hq (by positivity))
    rw [intervalIntegral.integral_const, smul_eq_mul] at k1 k2 k3
    have e1 := intervalIntegral.integral_sub i1 i2
    have e2 := intervalIntegral.integral_add_adjacent_intervals j1 j2
    have e3 := intervalIntegral.integral_add_adjacent_intervals (j1.trans j2) j3
    unfold CountCurve.curve
    rw [← e1, ← e3, ← e2]
    have e4 : (b - a)*(m*(q*(K*(c*l)))) = q*(|M| * c) := by simp only [K]; field_simp
    have e5 : q*(|M| * c) ≤ q*(M*c) :=
      mul_le_mul_of_nonpos_left (mul_le_mul_of_nonneg_right (le_abs_self M) c0.le) hq
    linarith
  -- the slope at q = 0
  have hd := (curve_deriv P p).hasDerivWithinAt (s := Iio 0)
  rw [hasDerivWithinAt_iff_tendsto_slope' (by simp)] at hd
  refine ge_of_tendsto hd ?_
  filter_upwards [Ioo_mem_nhdsLT (show -(1/2) < (0:ℝ) by norm_num)] with q hq
  rw [slope_def_field, sub_zero, le_div_iff_of_neg hq.2]
  linarith [big q hq.2.le hq.1.le]

/-- **The advantage of equal bins grows without bound.** For every M and all small c, the least limiting loss
over all prices, and so of hindsight over the numbers of fitted bins, is more than M times the least
limiting loss of equal bins. -/
theorem even_gain {f : ℝ → ℝ} (h : FactorFour.Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) (M : ℝ) :
    ∀ᶠ c : ℝ in 𝓝[>] 0, 0 < ⨅ p : ℝ, priceLoss f c p ∧
      M*(⨅ z : Ioc (0:ℝ) 1, evenCurve f c z) ≤ ⨅ p : ℝ, priceLoss f c p := by
  set I := ∫ x in (0:ℝ)..1, (deriv f x)^2 with hI
  have I0 : 0 ≤ I := intervalIntegral.integral_nonneg zero_le_one fun x _ => sq_nonneg _
  filter_upwards [price_gain h hne (|M| * (1 + I/12) + 1), Ioo_mem_nhdsGT zero_lt_one] with c h1 hc
  have c0 : 0 < c := hc.1
  have low : (|M| * (1 + I/12) + 1)*c ≤ ⨅ p : ℝ, priceLoss f c p := le_ciInf h1
  have up : (⨅ z : Ioc (0:ℝ) 1, evenCurve f c z) ≤ (1 + I/12)*c := by
    refine (ciInf_le ⟨0, forall_mem_range.mpr fun z => evenCurve_nonneg f c0 z.2.1⟩
      ⟨c, c0, hc.2.le⟩).trans_eq ?_
    simp only [evenCurve, ← hI]; field_simp
  have G0 : 0 ≤ ⨅ z : Ioc (0:ℝ) 1, evenCurve f c z :=
    Real.iInf_nonneg fun z => evenCurve_nonneg f c0 z.2.1
  constructor
  · exact (by positivity : 0 < (|M| * (1 + I/12) + 1)*c).trans_le low
  · have h2 : M*(⨅ z : Ioc (0:ℝ) 1, evenCurve f c z) ≤ |M| * ((1 + I/12)*c) :=
      (mul_le_mul_of_nonneg_right (le_abs_self M) G0).trans (mul_le_mul_of_nonneg_left up (abs_nonneg M))
    linarith

/-- **The same for samples.** For every M and all small c: once n is large, hindsight over the fits alone loses
at least M times as much on average as hindsight over the fits and equal bins together. -/
theorem even_gain_sample {f : ℝ → ℝ} (h : FactorFour.Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) (M : ℝ) :
    ∀ᶠ c : ℝ in 𝓝[>] 0, ∀ (w τ : ℕ → ℝ) (d : ∀ n, ∀ k : Numbers (w n), (Fin n → ℝ) → Fin (k + 1) → ℝ),
      Setting f c w τ d → ∀ᶠ n : ℕ in atTop,
        M*∫ X, hindsight f (joint (d n)) X ∂sampleLaw f n ≤ meanHindsight f (d n) := by
  filter_upwards [even_gain h hne (2*(|M| + 1)), self_mem_nhdsWithin] with c h1 hc w τ d S
  have hc : 0 < c := hc
  obtain ⟨h0, h1⟩ := h1
  set F := ⨅ p : ℝ, priceLoss f c p
  set G := ⨅ z : Ioc (0:ℝ) 1, evenCurve f c z
  have t1 := ((hindsight_price S).2.const_mul |M|).sub (hindsight_price S).1
  have h2 : |M| * min F G - F < 0 := by
    have a1 : |M| * min F G ≤ |M| * G := mul_le_mul_of_nonneg_left (min_le_right _ _) (abs_nonneg M)
    have a2 : 0 ≤ G := Real.iInf_nonneg fun z => evenCurve_nonneg f hc z.2.1
    nlinarith
  filter_upwards [t1.eventually (gt_mem_nhds h2), width_window hc one_pos S.width] with n h3 h4
  have hs : 0 < n*w n := zero_lt_one.trans_le h4.2.2.2.1
  have h5 : 0 ≤ ∫ X, hindsight f (joint (d n)) X ∂sampleLaw f n :=
    integral_nonneg fun X => Real.iInf_nonneg fun i => histLoss_nonneg _ _ _
  refine (mul_le_mul_of_nonneg_right (le_abs_self M) h5).trans ?_
  refine le_of_mul_le_mul_left (a := n*w n) ?_ hs
  linarith

end OracleCount.NumberPrice
