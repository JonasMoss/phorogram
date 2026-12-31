import StringBins.Perturb
import Mathlib.Tactic

/-! # The slope at 0 and the increment of the path

Let (a,b) be the bin of 0. Gaussian integration by parts gives E s(0) (w(h)-w(0)) ≤ E min(b,h)/(b-a)
(`slope_inc_le`). `StringBins.Next` bounds the right side by the probability that b < h. -/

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

end OracleCount.StringBins
