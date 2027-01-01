import Survey.Curves

/-! # Words and examples for `Survey/EqualFree.lean`

The integral R, the bound `priceOfEqual`, and the two densities that show what the bound can and cannot do. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace Survey
variable {f : ℝ → ℝ}

/-- R(f) = ∫ f'². -/
def R (f : ℝ → ℝ) : ℝ := ∫ x in (0:ℝ)..1, deriv f x^2

/-- The bound on R^(1/3) / J when the longest natural length is at most `t` times the shortest. -/
def priceOfEqual (t : ℝ) : ℝ := 2*(t^2+t+1)/(3*t*(t+1)) * (t*(t+1)/2)^(1/3:ℝ)

/-! ## At one point -/

theorem cube_root {y : ℝ} (hy : 0 ≤ y) : (y^(1/3:ℝ))^3 = y := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hy]; norm_num

theorem root_cube {y : ℝ} (hy : 0 ≤ y) : (y^3)^(1/3:ℝ) = y := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hy]; norm_num

/-- If d² = θ³ y then (y|d|)^(2/3) = θ y. -/
theorem two_thirds {y d θ : ℝ} (hy : 0 ≤ y) (hθ : 0 ≤ θ) (h : d^2 = θ^3*y) : (y*|d|)^(2/3:ℝ) = θ*y := by
  have h1 : 0 ≤ y*|d| := by positivity
  rw [← root_cube (mul_nonneg hθ hy), show (θ*y)^3 = (y*|d|)^2 by rw [mul_pow, mul_pow, sq_abs, h]; ring,
    ← Real.rpow_natCast, ← Real.rpow_mul h1]
  norm_num

theorem natural_nonneg {x : ℝ} (h : 0 ≤ f x) : 0 ≤ natural f x := by unfold natural; positivity

/-- f'² = θ³ f. Where f = 0 inside [0,1] its derivative is 0, since f ≥ 0. -/
theorem slope_natural (hf : Density f) {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) : deriv f x^2 = natural f x^3 * f x := by
  have h0 := hf.nonneg x (Ioo_subset_Icc_self hx)
  rw [natural, cube_root (by positivity)]
  rcases h0.eq_or_lt with h | h
  · have hm : IsLocalMin f x := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
      rw [← h]; exact hf.nonneg y (Ioo_subset_Icc_self hy)
    rw [hm.deriv_eq_zero]; simp [← h]
  · field_simp

theorem inner_ae01 : ∀ᵐ x ∂volume.restrict (Icc (0:ℝ) 1), x ∈ Ioo (0:ℝ) 1 := by
  rw [← restrict_Ioo_eq_restrict_Icc]; exact ae_restrict_mem measurableSet_Ioo

theorem unit_integral (g : ℝ → ℝ) : ∫ x in (0:ℝ)..1, g x = ∫ x in Icc (0:ℝ) 1, g x := by
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc]

theorem J_natural (hf : Density f) : J f = ∫ x in Icc (0:ℝ) 1, natural f x * f x := by
  rw [J, unit_integral]
  refine integral_congr_ae (inner_ae01.mono fun x hx => ?_)
  have h := hf.nonneg x (Ioo_subset_Icc_self hx)
  dsimp only
  exact two_thirds h (natural_nonneg h) (slope_natural hf hx)

theorem density_int (hf : Density f) : Integrable f (volume.restrict (Icc (0:ℝ) 1)) := by
  have h := hf.smooth.continuousOn
  rw [uIcc_of_le zero_le_one] at h
  exact h.integrableOn_Icc

theorem slope_int (hf : Density f) : Integrable (fun x => deriv f x^2) (volume.restrict (Icc (0:ℝ) 1)) := by
  rw [← restrict_Ioc_eq_restrict_Icc]
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hf.slope

theorem J_int (hf : Density f) : Integrable (fun x => natural f x * f x) (volume.restrict (Icc (0:ℝ) 1)) := by
  have hm : AEStronglyMeasurable (fun x => natural f x * f x) (volume.restrict (Icc (0:ℝ) 1)) := by
    have h1 := (density_int hf).aemeasurable
    have h2 := (slope_int hf).aemeasurable
    exact (((h2.div h1).pow_const _).mul h1).aestronglyMeasurable
  refine ((density_int hf).add (slope_int hf)).mono' hm (inner_ae01.mono fun x hx => ?_)
  rw [Pi.add_apply]
  have h := hf.nonneg x (Ioo_subset_Icc_self hx)
  have h1 := natural_nonneg h
  rw [Real.norm_of_nonneg (mul_nonneg h1 h), slope_natural hf hx]
  have : natural f x ≤ 1 + natural f x^3 := by nlinarith [mul_nonneg h1 (sq_nonneg (natural f x - 1)), sq_nonneg (natural f x - 1)]
  nlinarith

theorem price_cube {t : ℝ} (ht : 0 < t) : priceOfEqual t^3 = 4*(t^2+t+1)^3/(27*(t*(t+1))^2) := by
  rw [priceOfEqual, mul_pow, cube_root (by positivity)]; field_simp; ring

theorem price_pos {t : ℝ} (ht : 0 < t) : 0 < priceOfEqual t := by unfold priceOfEqual; positivity

/-! ## Densities made of two smooth pieces -/

/-- Integrals of a function that equals `p` left of `b` and `q` right of `b`. -/
theorem glue {F p q p' q' : ℝ → ℝ} {b : ℝ} (hb : b ∈ Ioo (0:ℝ) 1) (h1 : ∀ x < b, F x = p x) (h2 : ∀ x > b, F x = q x)
    (d1 : ∀ x, HasDerivAt p (p' x) x) (d2 : ∀ x, HasDerivAt q (q' x) x) (Φ : ℝ → ℝ → ℝ)
    (c1 : Continuous fun x => Φ (p x) (p' x)) (c2 : Continuous fun x => Φ (q x) (q' x)) :
    IntervalIntegrable (fun x => Φ (F x) (deriv F x)) volume 0 1 ∧ ∫ x in (0:ℝ)..1, Φ (F x) (deriv F x) =
      (∫ x in (0:ℝ)..b, Φ (p x) (p' x)) + ∫ x in b..1, Φ (q x) (q' x) := by
  have e1 : ∀ᵐ x ∂volume, x ∈ uIoc 0 b → Φ (p x) (p' x) = Φ (F x) (deriv F x) := by
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton b)] with x hx hx'
    rw [uIoc_of_le hb.1.le] at hx'
    have hl : x < b := lt_of_le_of_ne hx'.2 hx
    have : F =ᶠ[𝓝 x] p := by filter_upwards [Iio_mem_nhds hl] with y hy using h1 y hy
    rw [this.deriv_eq, (d1 x).deriv, h1 x hl]
  have e2 : ∀ᵐ x ∂volume, x ∈ uIoc b 1 → Φ (q x) (q' x) = Φ (F x) (deriv F x) := by
    refine .of_forall fun x hx => ?_
    rw [uIoc_of_le hb.2.le] at hx
    have : F =ᶠ[𝓝 x] q := by filter_upwards [Ioi_mem_nhds hx.1] with y hy using h2 y hy
    rw [this.deriv_eq, (d2 x).deriv, h2 x hx.1]
  have i1 := (c1.intervalIntegrable (μ := volume) 0 b).congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr e1)
  have i2 := (c2.intervalIntegrable (μ := volume) b 1).congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr e2)
  refine ⟨i1.trans i2, ?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals i1 i2, intervalIntegral.integral_congr_ae e1,
    intervalIntegral.integral_congr_ae e2]

/-- If θ has the value `a` on a part of mass `1 - p` and `t a` on the rest, where p = (t+2)/(2(t²+t+1)), then R^(1/3)
equals the bound. -/
theorem two_values {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    (a^3*(1 - (t+2)/(2*(t^2+t+1))) + (t*a)^3*((t+2)/(2*(t^2+t+1))))^(1/3:ℝ) =
      (a*(1 - (t+2)/(2*(t^2+t+1))) + t*a*((t+2)/(2*(t^2+t+1)))) * priceOfEqual t := by
  have e : a*(1 - (t+2)/(2*(t^2+t+1))) + t*a*((t+2)/(2*(t^2+t+1))) = a*(3*t*(t+1))/(2*(t^2+t+1)) := by
    field_simp; ring
  rw [e, ← root_cube (mul_nonneg (by positivity) (price_pos ht).le), mul_pow _ (priceOfEqual t), price_cube ht]
  congr 1
  field_simp; ring

/-- **The bound is sharp.** For every t > 1 there is a density in H¹[0,1] for which θ lies between some a > 0 and ta
everywhere except at one point, and R^(1/3) equals the bound. Its root is a line up to some point and a steeper line down. -/
theorem sharp_density {t : ℝ} (ht : 1 < t) : ∃ f, Density f ∧ ∃ a : ℝ, 0 < a ∧
    (∀ᵐ x ∂volume.restrict (Icc (0:ℝ) 1), a ≤ natural f x ∧ natural f x ≤ t*a) ∧
    R f^(1/3:ℝ) = J f * (2*(t^2+t+1)/(3*t*(t+1)) * (t*(t+1)/2)^(1/3:ℝ)) := by
  have ht0 : 0 < t := by linarith
  obtain ⟨T, hT, hT2⟩ : ∃ T : ℝ, 0 < T ∧ T^2 = t^3 := ⟨√(t^3), by positivity, Real.sq_sqrt (by positivity)⟩
  -- ρ is the ratio of the masses of the two parts, m that of the increments of g³ for the root g
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = (t+2)/(t*(2*t+1)) := ⟨_, rfl⟩
  have hρ0 : 0 < ρ := by rw [hρ]; positivity
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = ρ*T := ⟨_, rfl⟩
  have hm0 : 0 < m := by rw [hm]; positivity
  have root {y : ℝ} (h0 : 0 ≤ y) (h1 : y < 1) : ∃ u : ℝ, 0 ≤ u ∧ u < 1 ∧ u^3 = y :=
    ⟨y^(1/3:ℝ), by positivity, Real.rpow_lt_one h0 h1 (by norm_num), cube_root h0⟩
  obtain ⟨u, hu0, hu1, hu⟩ := root (y := m/(1+m)) (by positivity) ((div_lt_one (by positivity)).mpr (by linarith))
  obtain ⟨w, hw0, hw1, hw⟩ := root (y := 1/(1+m)) (by positivity) ((div_lt_one (by positivity)).mpr (by linarith))
  have hu' : 0 < 1 - u := by linarith
  have hw' : 0 < 1 - w := by linarith
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (1-u) + (1-w)/T := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hc]; positivity
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = (1-u)/c := ⟨_, rfl⟩
  have hb1 : u + c*b = 1 := by rw [hb]; field_simp; ring
  have hb2 : w + c*T*(1-b) = 1 := by
    have : c*(1-b) = (1-w)/T := by linear_combination hc - hb1
    rw [show c*T*(1-b) = T*(c*(1-b)) by ring, this]; field_simp; ring
  have hbI : b ∈ Ioo (0:ℝ) 1 := by
    constructor
    · rw [hb]; positivity
    · by_contra! h
      have : c*T*(1-b) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
      linarith
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = (1+ρ)/(3*c*(1+m)) := ⟨_, rfl⟩
  have hN0 : 0 < N := by rw [hN]; positivity
  let F : ℝ → ℝ := fun x => min (u + c*x) (w + c*T*(1-x)) * min (u + c*x) (w + c*T*(1-x)) / N
  let p : ℝ → ℝ := fun x => (u + c*x)^2/N
  let q : ℝ → ℝ := fun x => (w + c*T*(1-x))^2/N
  let p' : ℝ → ℝ := fun x => 2*(u + c*x)*c/N
  let q' : ℝ → ℝ := fun x => 2*(w + c*T*(1-x))*(-(c*T))/N
  have g1 (x : ℝ) : HasDerivAt (fun x => u + c*x) c x := by
    simpa using ((hasDerivAt_id x).const_mul c).const_add u
  have g2 (x : ℝ) : HasDerivAt (fun x => w + c*T*(1-x)) (-(c*T)) x := by
    simpa using (((hasDerivAt_id x).const_sub 1).const_mul (c*T)).const_add w
  have d1 (x : ℝ) : HasDerivAt p (p' x) x := by simpa [p, p'] using ((g1 x).pow 2).div_const N
  have d2 (x : ℝ) : HasDerivAt q (q' x) x := by simpa [q, q'] using ((g2 x).pow 2).div_const N
  have h1 : ∀ x < b, F x = p x := fun x hx => by
    have i1 : c*x ≤ c*b := by gcongr
    have i2 : c*T*(1-b) ≤ c*T*(1-x) := by gcongr
    simp only [F, p]; rw [min_eq_left (by linarith), sq]
  have h2 : ∀ x > b, F x = q x := fun x hx => by
    have i1 : c*b ≤ c*x := by gcongr
    have i2 : c*T*(1-x) ≤ c*T*(1-b) := by gcongr
    simp only [F, q]; rw [min_eq_right (by linarith), sq]
  have hp0 (x : ℝ) : 0 ≤ p x := by simp only [p]; positivity
  have hq0 (x : ℝ) : 0 ≤ q x := by simp only [q]; positivity
  have cp : Continuous p := by fun_prop
  have cq : Continuous q := by fun_prop
  have cp' : Continuous p' := by fun_prop
  have cq' : Continuous q' := by fun_prop
  -- θ³ is 4c²/N on the left and t³ times as much on the right
  obtain ⟨a, ha, haN⟩ : ∃ a : ℝ, 0 < a ∧ a^3 = 4*c^2/N := ⟨(4*c^2/N)^(1/3:ℝ), by positivity, cube_root (by positivity)⟩
  have s1 (x : ℝ) : p' x^2 = a^3 * p x := by rw [haN]; simp only [p, p']; field_simp; ring
  have s2 (x : ℝ) : q' x^2 = (t*a)^3 * q x := by
    rw [mul_pow, haN, ← hT2]; simp only [q, q']; field_simp; ring
  have m1 : ∫ x in (0:ℝ)..b, p x = 1/(1+ρ) := by
    have h (x : ℝ) : HasDerivAt (fun x => (u + c*x)^3/(3*c*N)) (p x) x := by
      refine (((g1 x).pow 3).div_const (3*c*N)).congr_deriv ?_
      simp only [p]; field_simp; norm_num; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => h x) (cp.intervalIntegrable _ _), hb1, mul_zero,
      add_zero, hu, hN]
    field_simp; ring
  have m2 : ∫ x in b..1, q x = ρ/(1+ρ) := by
    have h (x : ℝ) : HasDerivAt (fun x => -((w + c*T*(1-x))^3/(3*c*T*N))) (q x) x := by
      refine (((g2 x).pow 3).div_const (3*c*T*N)).neg.congr_deriv ?_
      simp only [q]; field_simp; norm_num; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => h x) (cq.intervalIntegrable _ _), hb2, sub_self,
      mul_zero, add_zero, hw, hN, hm]
    field_simp; ring
  have e1 : 1/(1+ρ) = 1 - (t+2)/(2*(t^2+t+1)) := by rw [hρ]; field_simp; ring
  have e2 : ρ/(1+ρ) = (t+2)/(2*(t^2+t+1)) := by rw [hρ]; field_simp; ring
  have I := fun Φ c1 c2 => glue (F := F) hbI h1 h2 d1 d2 Φ c1 c2
  have hF : Density F := by
    refine ⟨fun x _ => ?_, ?_, ?_, (I (fun _ d => d^2) (by fun_prop) (by fun_prop)).1⟩
    · simp only [F]; exact div_nonneg (mul_self_nonneg _) hN0.le
    · rw [(I (fun y _ => y) cp cq).2, m1, m2]; field_simp
    · have l1 : LipschitzWith (max (Real.toNNReal c) (Real.toNNReal (c*T))) fun x => min (u + c*x) (w + c*T*(1-x)) := by
        refine LipschitzWith.min (.of_dist_le_mul fun x y => le_of_eq ?_) (.of_dist_le_mul fun x y => le_of_eq ?_)
        · rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ hc0.le, ← abs_of_pos hc0, ← abs_mul, abs_of_pos hc0]
          congr 1; ring
        · rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (by positivity), ← abs_of_pos (mul_pos hc0 hT), ← abs_mul,
            abs_of_pos (mul_pos hc0 hT), abs_sub_comm]
          congr 1; ring
      have l2 := (l1.lipschitzOnWith (s := uIcc (0:ℝ) 1)).absolutelyContinuousOnInterval
      have l3 := (l2.fun_mul l2).const_mul (1/N)
      refine l3.congr fun x _ => ?_
      simp only [F]; ring
  have hR : R F = a^3*(1/(1+ρ)) + (t*a)^3*(ρ/(1+ρ)) := by
    rw [R, (I (fun _ d => d^2) (by fun_prop) (by fun_prop)).2]
    simp only [s1, s2, intervalIntegral.integral_const_mul, m1, m2]
  have hJ : J F = a*(1/(1+ρ)) + t*a*(ρ/(1+ρ)) := by
    rw [J, (I (fun y d => (y*|d|)^(2/3:ℝ)) ((cp.mul cp'.abs).rpow_const fun _ => .inr (by norm_num))
      ((cq.mul cq'.abs).rpow_const fun _ => .inr (by norm_num))).2]
    simp only [two_thirds (hp0 _) ha.le (s1 _), two_thirds (hq0 _) (mul_pos ht0 ha).le (s2 _),
      intervalIntegral.integral_const_mul, m1, m2]
  refine ⟨F, hF, a, ha, ?_, ?_⟩
  · have hta : a ≤ t*a := by nlinarith
    filter_upwards [inner_ae01, ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton b))] with x hx hxb
    rcases lt_or_gt_of_ne hxb with h | h
    · have e : F =ᶠ[𝓝 x] p := by filter_upwards [Iio_mem_nhds h] with y hy using h1 y hy
      have hpos : 0 < p x := by
        have := mul_pos hc0 hx.1
        simp only [p]; positivity
      have : natural F x = a := by
        rw [natural, e.deriv_eq, (d1 x).deriv, h1 x h, s1, mul_div_cancel_right₀ _ hpos.ne', root_cube ha.le]
      rw [this]; exact ⟨le_rfl, hta⟩
    · have e : F =ᶠ[𝓝 x] q := by filter_upwards [Ioi_mem_nhds h] with y hy using h2 y hy
      have hpos : 0 < q x := by
        have := mul_pos (mul_pos hc0 hT) (sub_pos.mpr hx.2)
        simp only [q]; positivity
      have : natural F x = t*a := by
        rw [natural, e.deriv_eq, (d2 x).deriv, h2 x h, s2, mul_div_cancel_right₀ _ hpos.ne',
          root_cube (by positivity)]
      rw [this]; exact ⟨hta, le_rfl⟩
  · rw [hR, hJ, e1, e2]; exact two_values ha ht0

/-- **No bound without the condition.** For every M, however large, and every ε > 0 there is a density in H¹[0,1] within ε
of the uniform one with R^(1/3) > M J. It is constant except for one short steep piece. -/
theorem steep_density (M : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ f, Density f ∧
    (∀ x ∈ Icc (0:ℝ) 1, |f x - 1| ≤ ε) ∧ M * J f < R f^(1/3:ℝ) := by
  -- a ramp of height h and length w
  obtain ⟨h, hh, hhε, hh1⟩ : ∃ h : ℝ, 0 < h ∧ h ≤ ε ∧ h ≤ 1 := ⟨min ε 1, by positivity, min_le_left _ _, min_le_right _ _⟩
  obtain ⟨K, hK, hMK⟩ : ∃ K : ℝ, 1 < K ∧ M ≤ K := ⟨|M| + 2, by linarith [abs_nonneg M], by linarith [le_abs_self M]⟩
  have hK0 : 0 < K := by linarith
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = 1/(2*K^2) := ⟨_, rfl⟩
  have hw0 : 0 < w := by rw [hw]; positivity
  have hw1 : w < 1 := by rw [hw, div_lt_one (by positivity)]; nlinarith
  let F : ℝ → ℝ := fun x => 1 + h*(w/2) - h*max (1 - x/w) 0
  let p : ℝ → ℝ := fun x => 1 + h*(w/2) - h*(1 - x/w)
  let q : ℝ → ℝ := fun _ => 1 + h*(w/2)
  have d1 (x : ℝ) : HasDerivAt p (h/w) x := by
    refine ((((hasDerivAt_id x).div_const w).const_sub 1).const_mul h |>.const_sub (1 + h*(w/2))).congr_deriv ?_
    ring
  have d2 (x : ℝ) : HasDerivAt q 0 x := hasDerivAt_const _ _
  have h1 : ∀ x < w, F x = p x := fun x hx => by
    simp only [F, p]; rw [max_eq_left]; rw [sub_nonneg, div_le_one hw0]; exact hx.le
  have h2 : ∀ x > w, F x = q x := fun x hx => by
    simp only [F, q]; rw [max_eq_right, mul_zero, sub_zero]; rw [sub_nonpos, one_le_div hw0]; exact hx.le
  have cp : Continuous p := by fun_prop
  have cq : Continuous q := by fun_prop
  have I := fun Φ c1 c2 => glue (F := F) ⟨hw0, hw1⟩ h1 h2 d1 d2 Φ c1 c2
  have hb (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : |F x - 1| ≤ h := by
    have i1 : max (1 - x/w) 0 ≤ 1 := max_le (by linarith [div_nonneg hx.1 hw0.le]) zero_le_one
    have i2 : 0 ≤ max (1 - x/w) 0 := le_max_right _ _
    have i3 := mul_le_mul_of_nonneg_left i1 hh.le
    have i4 := mul_nonneg hh.le i2
    have i5 : h*(w/2) ≤ h*1 := by gcongr; linarith
    have i6 : 0 < h*(w/2) := by positivity
    simp only [F]; rw [abs_le]; constructor <;> linarith
  have hF : Density F := by
    refine ⟨fun x hx => by linarith [(abs_le.mp (hb x hx)).1], ?_, ?_, (I (fun _ d => d^2) (by fun_prop) (by fun_prop)).1⟩
    · rw [(I (fun y _ => y) cp cq).2]
      have h3 (x : ℝ) : HasDerivAt (fun x => (1 + h*(w/2) - h)*x + h/w*(x^2/2)) (p x) x := by
        refine (((hasDerivAt_id x).const_mul _).add (((hasDerivAt_pow 2 x).div_const 2).const_mul _)).congr_deriv ?_
        simp only [p]; norm_num; field_simp; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => h3 x) (cp.intervalIntegrable _ _),
        intervalIntegral.integral_const, smul_eq_mul]
      field_simp; ring
    · have l1 : LipschitzWith (Real.toNNReal (1/w)) fun x : ℝ => max (1 - x/w) 0 := by
        refine LipschitzWith.max_const (.of_dist_le_mul fun x y => le_of_eq ?_) 0
        have : 0 < 1/w := by positivity
        rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ this.le, ← abs_of_pos this, ← abs_mul,
          show 1 - x/w - (1 - y/w) = -(1/w*(x-y)) by ring, abs_neg]
      have l2 := (l1.lipschitzOnWith (s := uIcc (0:ℝ) 1)).absolutelyContinuousOnInterval
      have l3 := (contDiff_const (c := 1 + h*(w/2)) (n := 1)).contDiffOn.absolutelyContinuousOnInterval (a := 0) (b := 1)
      exact l3.fun_sub (l2.const_mul h)
  refine ⟨F, hF, fun x hx => (hb x hx).trans hhε, ?_⟩
  have hR : R F = h^2/w := by
    rw [R, (I (fun _ d => d^2) (by fun_prop) (by fun_prop)).2]
    simp; field_simp
  have hJ : J F ≤ w*(2*(h/w))^(2/3:ℝ) := by
    have cJ : Continuous fun x => (p x*|h/w|)^(2/3:ℝ) := (cp.mul continuous_const).rpow_const fun _ => .inr (by norm_num)
    rw [J, (I (fun y d => (y*|d|)^(2/3:ℝ)) cJ (by simp [continuous_const])).2]
    have e0 : ∫ x in w..1, (q x*|(0:ℝ)|)^(2/3:ℝ) = 0 := by simp
    rw [e0, add_zero]
    have := intervalIntegral.integral_mono_on hw0.le (cJ.intervalIntegrable 0 w)
      (continuous_const.intervalIntegrable (μ := volume) 0 w) (g := fun _ => (2*(h/w))^(2/3:ℝ)) fun x hx => ?_
    · simpa using this
    have hx1 : x ∈ Icc (0:ℝ) 1 := ⟨hx.1, hx.2.trans hw1.le⟩
    have e : p x = 1 + h*(w/2) - h*(1 - x/w) := rfl
    have i1 : x/w ≤ 1 := (div_le_one hw0).mpr hx.2
    have i0 : 0 ≤ x/w := div_nonneg hx.1 hw0.le
    have i2 : h*(1 - x/w) ≤ h*1 := by gcongr; linarith
    have i3 : 0 ≤ h*(1 - x/w) := mul_nonneg hh.le (by linarith)
    have i4 : h*(w/2) ≤ 1*1 := by gcongr; linarith
    have i5 : 0 < h*(w/2) := by positivity
    rw [abs_of_pos (by positivity)]
    have i6 : 0 ≤ p x := by rw [e]; linarith
    have i7 : p x ≤ 2 := by rw [e]; linarith
    gcongr
  have hJ0 : 0 ≤ J F := intervalIntegral.integral_nonneg zero_le_one fun x hx =>
    Real.rpow_nonneg (mul_nonneg (hF.nonneg x hx) (abs_nonneg _)) _
  have hR0 : 0 ≤ R F := by rw [hR]; positivity
  refine (mul_le_mul_of_nonneg_right hMK hJ0).trans_lt ?_
  refine lt_of_pow_lt_pow_left₀ 3 (by positivity) ?_
  rw [cube_root hR0, hR]
  have e : (w*(2*(h/w))^(2/3:ℝ))^3 = 4*w*h^2 := by
    rw [mul_pow, ← Real.rpow_natCast ((2*(h/w))^(2/3:ℝ)), ← Real.rpow_mul (by positivity)]
    norm_num; field_simp; norm_num
  calc (K * J F)^3 ≤ (K*(w*(2*(h/w))^(2/3:ℝ)))^3 := by gcongr
    _ = K^3*(4*w*h^2) := by rw [mul_pow, e]
    _ < h^2/w := by
      have hw2 : w * (2*K^2) = 1 := by rw [hw]; field_simp
      rw [lt_div_iff₀ hw0]
      have h3 : K^3*(4*w*h^2)*w*K = h^2*(w*(2*K^2))^2 := by ring
      rw [hw2, one_pow, mul_one] at h3
      have h4 : 0 < K^3*(4*w*h^2)*w := by positivity
      nlinarith

end Survey
