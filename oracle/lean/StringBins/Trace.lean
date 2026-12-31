import StringBins.Perturb
import Mathlib.Tactic

/-! # The slope at 0, the increment of the path, and the next vertex

Let (a,b) be the bin of 0. Gaussian integration by parts gives E s(0) (w(h)-w(0)) ≤ E min(b,h)/(b-a)
(`slope_inc_le`). The function min(b-x,h)(x-a)/(b-a) of the bin of x is 0 at both ends, so by
stationarity the right side is at most the probability that b < h (`ratio_le`). -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace OracleCount.StringBins
open StringShare
open OracleCount.Penalised.Local (Path)

variable {a b c ε h t x : ℝ} {w : Path}

theorem exp_inc (hh : 0 < h) (c : ℝ) : Integrable (fun w => Real.exp (c*inc 0 h w)) motion := by
  have h1 : Integrable (fun x : ℝ => Real.exp (c*x)) (motion.map (inc 0 h)) := by
    rw [inc_law hh]; exact integrable_exp_mul_gaussianReal c
  exact h1.comp_measurable (inc_meas 0 h)

/-- A bound for the difference quotients of the density. -/
def big (h : ℝ) (w : Path) : ℝ := Real.exp (2*(|inc 0 h w| + h))

theorem big_L2 (hh : 0 < h) : MemLp (big h) 2 motion := by
  have hm : Measurable (big h) := (((continuous_abs.measurable.comp (inc_meas 0 h)).add_const h).const_mul 2).exp
  refine (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2 ?_
  refine (((exp_inc hh 4).add (exp_inc hh (-4))).mul_const (Real.exp (4*h))).mono'
    (hm.pow_const 2).aestronglyMeasurable (ae_of_all _ fun w => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have e : big h w^2 = Real.exp (4*|inc 0 h w|) * Real.exp (4*h) := by
    unfold big; rw [← Real.exp_natCast_mul, ← Real.exp_add]; congr 1; push_cast; ring
  rw [e]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  change _ ≤ Real.exp _ + Real.exp _
  rcases abs_cases (inc 0 h w) with ⟨h1, -⟩ | ⟨h1, -⟩ <;> rw [h1]
  · linarith [Real.exp_pos (-4*inc 0 h w)]
  · rw [show 4 * -inc 0 h w = -4*inc 0 h w by ring]; linarith [Real.exp_pos (4*inc 0 h w)]

theorem dens_near (hh : 0 < h) (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (w : Path) :
    |1 - dens h ε w| ≤ ε * big h w := by
  set y := -ε*inc 0 h w - ε^2*h/2
  set z := |inc 0 h w| + h
  have hz : 0 ≤ z := by positivity
  have hx := abs_le.1 (le_refl |inc 0 h w|)
  have hy : |y| ≤ ε*z := by
    have e2 : ε^2*h/2 ≤ ε*h := by nlinarith [mul_nonneg h0 hh.le]
    have e3 : 0 ≤ ε^2*h/2 := by positivity
    have e4 := mul_le_mul_of_nonneg_left hx.1 h0
    have e5 := mul_le_mul_of_nonneg_left hx.2 h0
    exact abs_le.2 ⟨by simp only [y, z]; linarith, by simp only [y, z]; nlinarith [mul_nonneg h0 hh.le]⟩
  have hz1 : ε*z ≤ z := by nlinarith
  have h2 : |1 - Real.exp y| ≤ |y| * Real.exp |y| := by
    have a1 := Real.add_one_le_exp y
    have a2 := Real.add_one_le_exp (-y)
    have a3 := Real.exp_pos y
    have a4 : Real.exp y * Real.exp (-y) = 1 := by rw [← Real.exp_add]; simp
    rcases le_total 0 y with hy0 | hy0
    · rw [abs_of_nonneg hy0, abs_of_nonpos (by linarith)]
      nlinarith [mul_le_mul_of_nonneg_left a2 a3.le]
    · rw [abs_of_nonpos hy0, abs_of_nonneg (by linarith [Real.exp_le_one_iff.2 hy0])]
      nlinarith [Real.one_le_exp (neg_nonneg.2 hy0)]
  refine h2.trans ?_
  have h3 : Real.exp |y| ≤ Real.exp z := Real.exp_le_exp.2 (hy.trans hz1)
  have h4 : z * Real.exp z ≤ big h w := by
    have : z ≤ Real.exp z := by linarith [Real.add_one_le_exp z]
    calc _ ≤ Real.exp z * Real.exp z := by gcongr
      _ = _ := by rw [← Real.exp_add]; unfold big; congr 1; ring
  calc _ ≤ (ε*z) * Real.exp z := mul_le_mul hy h3 (Real.exp_pos _).le (by positivity)
    _ = ε*(z*Real.exp z) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h4 h0

theorem dens_deriv (h : ℝ) (w : Path) : Tendsto (fun n : ℕ => (1 - dens h (1/((n:ℝ)+1)) w)/(1/((n:ℝ)+1)))
    atTop (𝓝 (inc 0 h w)) := by
  have h1 : HasDerivAt (fun ε : ℝ => -dens h ε w) (inc 0 h w) 0 := by
    unfold dens
    have := (((hasDerivAt_id (0:ℝ)).neg.mul_const (inc 0 h w)).sub
      ((((hasDerivAt_id (0:ℝ)).pow 2).mul_const h).div_const 2)).exp.neg
    refine (this.congr_of_eventuallyEq (.of_forall fun ε => ?_)).congr_deriv ?_
    · simp
    · simp
  have h2 : Tendsto (fun n : ℕ => 1/((n:ℝ)+1)) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      .of_forall fun n => (Nat.one_div_pos_of_nat (α := ℝ)).ne'⟩
  refine (h1.tendsto_slope.comp h2).congr fun n => ?_
  have h3 : dens h 0 w = 1 := by simp [dens]
  simp only [Function.comp, slope_def_field, h3, sub_zero]
  ring

theorem slope_L2 : MemLp (StringShare.slope · 0) 2 motion := slope_cube.mono_exponent (by norm_num)

/-- **Integration by parts**, for a function g of the slope that grows at most like the slope. -/
theorem slope_inc_le (hh : 0 < h) {g : ℝ → ℝ} (hgm : Measurable g) (hg0 : ∀ s, |g s| ≤ |s|)
    (hg : ∀ s t, t ≤ s → g s - g t ≤ s - t) : ∫ w, g (StringShare.slope w 0) * inc 0 h w ∂motion ≤
    ∫ w, min (rgt w 0) h/(rgt w 0 - lft w 0) ∂motion := by
  let e (n : ℕ) : ℝ := 1/((n:ℝ)+1)
  have he0 (n) : 0 < e n := Nat.one_div_pos_of_nat
  have he1 (n) : e n ≤ 1 := by
    simp only [e]; rw [div_le_one (by positivity)]; linarith [(n.cast_nonneg : (0:ℝ) ≤ n)]
  have hSm : AEMeasurable (fun w => g (StringShare.slope w 0)) motion := hgm.comp_aemeasurable slope_meas
  have hgL : MemLp (fun w => g (StringShare.slope w 0)) 2 motion :=
    slope_L2.mono hSm.aestronglyMeasurable (ae_of_all _ fun w => by simpa using hg0 _)
  have hSB : Integrable (fun w => |g (StringShare.slope w 0)| * big h w) motion :=
    hgL.abs.integrable_mul (big_L2 hh)
  have hd (n) : Integrable (fun w => dens h (e n) w * g (StringShare.slope w 0)) motion := by
    refine ((hgL.integrable one_le_two).abs.add hSB).mono'
      ((dens_meas h _).aemeasurable.mul hSm).aestronglyMeasurable (ae_of_all _ fun w => ?_)
    have h1 := dens_near hh (he0 n).le (he1 n) w
    have h2 : 0 ≤ big h w := (Real.exp_pos _).le
    have h3 : 0 ≤ dens h (e n) w := (Real.exp_pos _).le
    have h4 : dens h (e n) w ≤ 1 + big h w := by
      have := (abs_le.1 h1).1
      nlinarith [he1 n]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h3]
    refine (mul_le_mul_of_nonneg_right h4 (abs_nonneg _)).trans (le_of_eq ?_)
    change _ = |g (StringShare.slope w 0)| + |g (StringShare.slope w 0)| * big h w
    ring
  have hq (n) : Integrable (fun w => g (StringShare.slope (down h (e n) w) 0)) motion :=
    down_integrable hh _ hSm (hd n)
  -- the difference quotients
  have h1 : Tendsto (fun n => ∫ w, g (StringShare.slope w 0) * ((1 - dens h (e n) w)/e n) ∂motion) atTop
      (𝓝 (∫ w, g (StringShare.slope w 0) * inc 0 h w ∂motion)) := by
    refine tendsto_integral_of_dominated_convergence (fun w => |g (StringShare.slope w 0)| * big h w)
      (fun n => (hSm.mul (((dens_meas h _).const_sub 1).div_const _).aemeasurable).aestronglyMeasurable)
      hSB (fun n => ae_of_all _ fun w => ?_) (ae_of_all _ fun w => (dens_deriv h w).const_mul _)
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (he0 n)]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [div_le_iff₀ (he0 n), mul_comm]
    exact dens_near hh (he0 n).le (he1 n) w
  have h2 (n) : ∫ w, g (StringShare.slope w 0) * ((1 - dens h (e n) w)/e n) ∂motion =
      ∫ w, (g (StringShare.slope w 0) - g (StringShare.slope (down h (e n) w) 0))/e n ∂motion := by
    rw [integral_div, integral_sub (hgL.integrable one_le_two) (hq n), down_integral hh _ hSm,
      ← integral_sub (hgL.integrable one_le_two) (hd n), ← integral_div]
    exact integral_congr_ae (ae_of_all _ fun w => by beta_reduce; ring)
  let v (n : ℕ) (w : Path) : ℝ :=
    min (rgt w 0) h/(rgt w 0 - max (lft (down h (e n) w) 0) (lft w 0))
  have hgood : ∀ᵐ w ∂motion, StringShare.Tame w ∧ ¬ Touch w 0 ∧ ∀ n, ¬ Touch (down h (e n) w) 0 := by
    filter_upwards [motion_tame, zero_free, ae_all_iff.2 fun n => (down_qmp hh (e n)).ae zero_free]
      with w a b c using ⟨a, b, c⟩
  have hvm (n) : AEMeasurable (v n) motion :=
    (rgt_meas.min aemeasurable_const).div (rgt_meas.sub
      ((lft_meas.comp_quasiMeasurePreserving (down_qmp hh (e n))).max lft_meas))
  have hv1 (n) : ∀ᵐ w ∂motion, 0 ≤ v n w ∧ v n w ≤ 1 := by
    filter_upwards [hgood] with w ⟨a1, a2, a3⟩
    obtain ⟨b1, b2, -⟩ := line_above a1 a2
    exact ratio_mem b2 hh.le (max_le (line_above (down_tame hh.le (he0 n).le a1) (a3 n)).1.le b1.le)
  have hvi (n) : Integrable (v n) motion :=
    (integrable_const (1:ℝ)).mono' (hvm n).aestronglyMeasurable ((hv1 n).mono fun w hw => by
      rw [Real.norm_of_nonneg hw.1]; exact hw.2)
  have h3 : Tendsto (fun n => ∫ w, v n w ∂motion) atTop
      (𝓝 (∫ w, min (rgt w 0) h/(rgt w 0 - lft w 0) ∂motion)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun n => (hvm n).aestronglyMeasurable) (integrable_const _)
      (fun n => (hv1 n).mono fun w hw => by rw [Real.norm_of_nonneg hw.1]; exact hw.2) ?_
    filter_upwards [hgood] with w ⟨a1, a2, a3⟩
    obtain ⟨b1, b2, -⟩ := line_above a1 a2
    have := lft_move hh.le (fun n => (he0 n).le) tendsto_one_div_add_atTop_nhds_zero_nat a1 a2 a3
    exact tendsto_const_nhds.div (tendsto_const_nhds.sub this) (by linarith)
  refine le_of_tendsto_of_tendsto' h1 h3 fun n => ?_
  rw [h2 n]
  refine integral_mono_ae (((hgL.integrable one_le_two).sub (hq n)).div_const _) (hvi n) ?_
  filter_upwards [hgood] with w ⟨a1, a2, a3⟩
  obtain ⟨b1, b2, -⟩ := line_above a1 a2
  have c1 := (line_above (down_tame hh.le (he0 n).le a1) (a3 n)).1
  have c0 := slope_move hh.le (he0 n).le a1 a2 (a3 n)
  have c2 := (hg _ _ (sub_nonneg.1 c0.1)).trans c0.2
  rw [div_le_iff₀ (he0 n), mul_comm]
  refine c2.trans (mul_le_mul_of_nonneg_left ?_ (he0 n).le)
  have c3 : max (lft (down h (e n) w) 0) (lft w 0) < 0 := max_lt c1 b1
  exact div_le_div_of_nonneg_left (le_min b2.le hh.le) (by linarith)
    (by linarith [le_max_left (lft (down h (e n) w) 0) (lft w 0)])

/-! ### Stationarity -/

/-- The derivative of a stationary function has mean 0. -/
theorem stat_mean {G D : Path → ℝ → ℝ} (hG : Integrable (G · 0) motion) (hD : Integrable (D · 0) motion)
    (sG : ∀ᵐ w ∂motion, ∀ x, G (see x w) 0 = G w x) (sD : ∀ᵐ w ∂motion, ∀ x, D (see x w) 0 = D w x)
    (hf : ∀ᵐ w ∂motion, ∫ x in (0:ℝ)..1, D w x = G w 1 - G w 0) : ∫ w, D w 0 ∂motion = 0 := by
  have inv {f : Path → ℝ} (hf : Integrable f motion) (x : ℝ) :
      ∫ w, f (see x w) ∂motion = ∫ w, f w ∂motion := by
    have h3 : AEStronglyMeasurable f (motion.map (see x)) :=
      (see_law x).map_eq.symm ▸ hf.aestronglyMeasurable
    rw [← integral_map (see_meas x).aemeasurable h3, (see_law x).map_eq]
  have hj : Integrable (fun p : ℝ × Path => D (see p.1 p.2) 0) (StringShare.unit.prod motion) :=
    (see_prod StringShare.unit).integrable_comp_of_integrable (hD.comp_snd StringShare.unit)
  have h1 : ∫ w, (∫ x in (0:ℝ)..1, D (see x w) 0) ∂motion = ∫ w, D w 0 ∂motion := by
    simp only [intervalIntegral.integral_of_le zero_le_one]
    rw [← integral_integral_swap (f := fun x w => D (see x w) 0) hj]
    simp only [inv hD]
    simp
  have h4 : ∫ w, (∫ x in (0:ℝ)..1, D (see x w) 0) ∂motion = ∫ w, (G (see 1 w) 0 - G w 0) ∂motion := by
    refine integral_congr_ae ?_
    filter_upwards [sG, sD, hf] with w a b c
    simp only [a, b]; exact c
  have h5 : Integrable (fun w => G (see 1 w) 0) motion := (see_law 1).integrable_comp_of_integrable hG
  rw [← h1, h4, integral_sub h5 hG, inv hG, sub_self]

/-- The distance to the next vertex, cut at h, times the relative place in the bin. -/
def cap (h : ℝ) (w : Path) (x : ℝ) : ℝ :=
  min (rgt w x - x) h * ((x - lft w x)/(rgt w x - lft w x))

/-- Its derivative. -/
def capD (h : ℝ) (w : Path) (x : ℝ) : ℝ :=
  min (rgt w x - x) h/(rgt w x - lft w x) -
    if rgt w x - x < h then (x - lft w x)/(rgt w x - lft w x) else 0

theorem place_mem (hw : StringShare.Tame w) (x : ℝ) :
    0 ≤ (x - lft w x)/(rgt w x - lft w x) ∧ (x - lft w x)/(rgt w x - lft w x) ≤ 1 := by
  obtain ⟨c, c1, c2, -⟩ := bin_spec hw x
  exact ⟨div_nonneg (by linarith) (by linarith), div_le_one_of_le₀ (by linarith) (by linarith)⟩

theorem cap_lip (hh : 0 < h) (hw : StringShare.Tame w) (hxy : x ≤ t) :
    |cap h w t - cap h w x| ≤ 2*(t - x) := by
  obtain ⟨c, c1, c2, c3, c4⟩ := bin_spec hw x
  obtain ⟨d, d1, d2, d3, d4⟩ := bin_spec hw t
  have p1 := place_mem hw x
  have p2 := place_mem hw t
  have m1 : 0 ≤ min (rgt w x - x) h := le_min (by linarith) hh.le
  have m2 : 0 ≤ min (rgt w t - t) h := le_min (by linarith) hh.le
  by_cases hr : rgt w x ≤ t
  · have h1 : rgt w x ≤ lft w t := le_lft ⟨c, c4⟩ hr
    have q1 : cap h w x ≤ t - x := (mul_le_mul_of_nonneg_left p1.2 m1).trans (by
      rw [mul_one]; exact (min_le_left _ _).trans (by linarith))
    have q2 : cap h w t ≤ t - x := by
      have : cap h w t ≤ t - lft w t := by
        rcases (d1.trans d2).eq_or_lt with e | e
        · unfold cap; rw [← e, sub_self, div_zero, mul_zero]; linarith
        · unfold cap
          rw [← mul_div_assoc, div_le_iff₀ (by linarith), mul_comm]
          exact mul_le_mul_of_nonneg_left ((min_le_left _ _).trans (by linarith)) (by linarith)
      linarith
    have q3 : 0 ≤ cap h w x := mul_nonneg m1 p1.1
    have q4 : 0 ≤ cap h w t := mul_nonneg m2 p2.1
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · have e : lft w t = lft w x ∧ rgt w t = rgt w x := by
      rcases lt_or_eq_of_le (c1.trans hxy) with h1 | h1
      · exact same_bin hw h1 (not_le.1 hr)
      · have : t = x := le_antisymm (h1 ▸ c1) hxy
        rw [this]; exact ⟨rfl, rfl⟩
    have hl : 0 < rgt w x - lft w x := by linarith [not_le.1 hr]
    unfold cap
    rw [e.1, e.2]
    rw [e.1, e.2] at p2
    have k1 : min (rgt w x - t) h ≤ min (rgt w x - x) h := min_le_min_right _ (by linarith)
    have k2 : min (rgt w x - x) h - (t-x) ≤ min (rgt w x - t) h := by
      rcases min_cases (rgt w x - t) h with ⟨h1, -⟩ | ⟨h1, -⟩ <;> rw [h1]
      · linarith [min_le_left (rgt w x - x) h]
      · linarith [min_le_right (rgt w x - x) h]
    have k3 : (t - lft w x)/(rgt w x - lft w x) =
        (x - lft w x)/(rgt w x - lft w x) + (t-x)/(rgt w x - lft w x) := by ring
    have k4 : min (rgt w x - t) h * ((t-x)/(rgt w x - lft w x)) ≤ t - x := by
      rw [← mul_div_assoc, div_le_iff₀ hl, mul_comm]
      exact mul_le_mul_of_nonneg_left ((min_le_left _ _).trans (by linarith)) (by linarith)
    have k5 : 0 ≤ min (rgt w x - t) h * ((t-x)/(rgt w x - lft w x)) :=
      mul_nonneg (le_min (by linarith [not_le.1 hr]) hh.le) (div_nonneg (by linarith) hl.le)
    rw [k3]
    set p := (x - lft w x)/(rgt w x - lft w x)
    have k6 : (min (rgt w x - x) h - min (rgt w x - t) h)*p ≤ t - x := by
      have := mul_le_mul_of_nonneg_left p1.2 (sub_nonneg.2 k1)
      linarith
    have k7 := mul_nonneg (sub_nonneg.2 k1) p1.1
    exact abs_le.2 ⟨by nlinarith, by nlinarith⟩

theorem cap_ftc (hh : 0 < h) (hw : StringShare.Tame w) (ht : ∀ᵐ x, ¬ Touch w x) :
    ∫ x in (0:ℝ)..1, capD h w x = cap h w 1 - cap h w 0 := by
  have hcount : ∀ᵐ x : ℝ, ¬ (¬ Touch w x ∧ rgt w x - x = h) := by
    have hc : (range fun q : ℚ => rgt w q - h).Countable := countable_range _
    refine (ae_iff.2 ?_)
    refine measure_mono_null (fun x hx => ?_) (hc.measure_zero volume)
    simp only [not_not, mem_ofPred_eq] at hx
    obtain ⟨a1, a2, -⟩ := line_above hw hx.1
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (a1.trans a2)
    exact ⟨q, by beta_reduce; rw [(same_bin hw hq1 hq2).2]; linarith [hx.2]⟩
  refine (ftc (K := 2) zero_le_one (fun x _ y _ hxy => cap_lip hh hw hxy) ?_).2
  filter_upwards [ht, hcount] with x hx hx'
  obtain ⟨a1, a2, -⟩ := line_above hw hx
  have hl : rgt w x - lft w x ≠ 0 := by linarith
  have hne : rgt w x - x ≠ h := fun h1 => hx' ⟨hx, h1⟩
  have d2 : HasDerivAt (fun y => (y - lft w x)/(rgt w x - lft w x)) (1/(rgt w x - lft w x)) x :=
    ((hasDerivAt_id x).sub_const (lft w x)).div_const _
  have d1 : HasDerivAt (fun y => min (rgt w x - y) h) (if rgt w x - x < h then -1 else 0) x := by
    split_ifs with h1
    · refine ((hasDerivAt_id x).const_sub (rgt w x)).congr_of_eventuallyEq ?_
      have hc : ContinuousAt (fun y => rgt w x - y) x := by fun_prop
      filter_upwards [hc.eventually_lt_const h1] with y hy using min_eq_left hy.le
    · refine (hasDerivAt_const x h).congr_of_eventuallyEq ?_
      have hc : ContinuousAt (fun y => rgt w x - y) x := by fun_prop
      filter_upwards [hc.eventually_const_lt (lt_of_le_of_ne (not_lt.1 h1) hne.symm)] with y hy
        using min_eq_right hy.le
  have h1 := d1.mul d2
  refine (h1.congr_of_eventuallyEq ((same_near hw hx).mono fun y hy => ?_)).congr_deriv ?_
  · simp only [cap, hy.1, hy.2, Pi.mul_apply]
  · unfold capD; split_ifs <;> ring

/-- **The next vertex.** -/
theorem ratio_le (hh : 0 < h) : ∫ w, min (rgt w 0) h/(rgt w 0 - lft w 0) ∂motion ≤
    motion.real {w | rgt w 0 < h} := by
  let P : Path → ℝ := fun w => if rgt w 0 < h then -lft w 0/(rgt w 0 - lft w 0) else 0
  let Q : Path → ℝ := fun w => min (rgt w 0) h/(rgt w 0 - lft w 0)
  have hpair : AEMeasurable (fun w => (lft w 0, rgt w 0)) motion := lft_meas.prodMk rgt_meas
  have mP : AEMeasurable P motion := by
    have : Measurable fun p : ℝ × ℝ => if p.2 < h then -p.1/(p.2-p.1) else 0 :=
      Measurable.ite (measurableSet_lt measurable_snd measurable_const) (by fun_prop) measurable_const
    exact this.comp_aemeasurable hpair
  have mQ : AEMeasurable Q motion := (rgt_meas.min aemeasurable_const).div (rgt_meas.sub lft_meas)
  have bd : ∀ᵐ w ∂motion, (0 ≤ P w ∧ P w ≤ 1) ∧ 0 ≤ Q w ∧ Q w ≤ 1 := by
    filter_upwards [motion_tame, zero_free] with w h1 h2
    obtain ⟨a1, a2, -⟩ := line_above h1 h2
    refine ⟨?_, ratio_mem a2 hh.le a1.le⟩
    have := place_mem h1 0
    simp only [zero_sub] at this
    simp only [P]
    split_ifs
    · exact this
    · exact ⟨le_rfl, zero_le_one⟩
  have iP : Integrable P motion := (integrable_const (1:ℝ)).mono' mP.aestronglyMeasurable
    (bd.mono fun w hw => by rw [Real.norm_of_nonneg hw.1.1]; exact hw.1.2)
  have iQ : Integrable Q motion := (integrable_const (1:ℝ)).mono' mQ.aestronglyMeasurable
    (bd.mono fun w hw => by rw [Real.norm_of_nonneg hw.2.1]; exact hw.2.2)
  have eD (w : Path) : capD h w 0 = Q w - P w := by simp only [capD, sub_zero, zero_sub, P, Q]
  have mG : AEMeasurable (cap h · 0) motion :=
    ((rgt_meas.sub_const 0).min aemeasurable_const).mul
      ((lft_meas.const_sub 0).div (rgt_meas.sub lft_meas))
  have iG : Integrable (cap h · 0) motion := by
    refine (integrable_const h).mono' mG.aestronglyMeasurable (motion_tame.mono fun w hw => ?_)
    obtain ⟨c, c1, c2, -⟩ := bin_spec hw 0
    have p := place_mem hw 0
    have m0 : 0 ≤ min (rgt w 0 - 0) h := le_min (by linarith) hh.le
    change ‖min (rgt w 0 - 0) h * _‖ ≤ _
    rw [Real.norm_of_nonneg (mul_nonneg m0 p.1)]
    calc _ ≤ h*1 := mul_le_mul (min_le_right _ _) p.2 p.1 hh.le
      _ = h := mul_one h
  have hz := stat_mean (G := cap h) (D := capD h) iG (by simp only [eD]; exact iQ.sub iP)
    (motion_tame.mono fun w hw x => by
      unfold cap; rw [(see_bin hw x).1, (see_bin hw x).2]; congr 1 <;> [skip; congr 1] <;> ring_nf)
    (motion_tame.mono fun w hw x => by
      unfold capD; rw [(see_bin hw x).1, (see_bin hw x).2]
      rw [show rgt w x - x - (lft w x - x) = rgt w x - lft w x by ring, sub_zero, zero_sub, neg_sub])
    (by filter_upwards [motion_tame, not_touch] with w h1 h2 using cap_ftc hh h1 h2)
  simp only [eD] at hz
  rw [integral_sub iQ iP] at hz
  have hn : NullMeasurableSet {w | rgt w 0 < h} motion :=
    nullMeasurableSet_lt rgt_meas aemeasurable_const
  calc _ = ∫ w, P w ∂motion := by linarith
    _ ≤ ∫ w, {w | rgt w 0 < h}.indicator (fun _ => (1:ℝ)) w ∂motion := by
        refine integral_mono_ae iP ((integrable_const (1:ℝ)).indicator₀ hn) (bd.mono fun w hw => ?_)
        by_cases h1 : rgt w 0 < h
        · rw [indicator_of_mem (show w ∈ {w | rgt w 0 < h} from h1)]; exact hw.1.2
        · rw [indicator_of_notMem (show w ∉ {w | rgt w 0 < h} from h1)]; simp [P, h1]
    _ = _ := by rw [integral_indicator₀ hn]; simp

end OracleCount.StringBins
