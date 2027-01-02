module

public import RegularSecond.LineSpline.ErrorBound

/-! # The L¹ distance between f and its bin means

It is $o(1/\sqrt{\log n})$ near m₀ if $f'\in L^1$ or $\mathbb E(\log^+|X|)^{1/2}<\infty$. This is used
only for the version that keeps every observation. -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
open OracleCount.RegularSecond.Spline (Ord ord_small ords)
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.LineSpline

variable {U : Set ℝ} {f v : ℝ → ℝ} {C c h : ℝ} {m n : ℕ}

theorem dev_int (hh : 0 < h) (hf : Integrable f) : Integrable (dev f h) :=
  hf.sub (integrable_avg hh hf)

/-- If the slope is integrable. -/
theorem spread_slope (D : Dens U f v C) (hh : 0 < h) (hv : Integrable v) :
    spread f h ≤ h * ∫ x, |v x| := by
  rw [← integral_avg (a := 0) hh hv.abs, ← integral_const_mul]
  refine integral_mono (dev_int hh D.integrable).abs ((integrable_avg hh hv.abs).const_mul _) fun x => ?_
  have e : h * avg (fun t => |v t|) h 0 x = ∫ t in cell h 0 (bin h 0 x), |v t| := by
    rw [avg, mass]; field_simp
  dsimp only
  rw [e]
  refine dev_le hh D.h1.sq fun y hy => ?_
  rw [D.h1.incell D.dom hh hy (mem_bin hh x)]
  have h2 := intervalIntegral.norm_integral_le_integral_norm_uIoc (f := v) (μ := volume) (a := y) (b := x)
  simp only [Real.norm_eq_abs] at h2
  refine h2.trans ?_
  refine setIntegral_mono_set hv.abs.integrableOn (.of_forall fun _ => abs_nonneg _) ?_
  suffices H : uIoc y x ⊆ cell h 0 (bin h 0 x) from H.eventuallySubset
  rcases le_total y x with h1 | h1
  · rw [uIoc_of_le h1]; exact cell_sub hy (mem_bin hh x)
  · rw [uIoc_of_ge h1]; exact cell_sub (mem_bin hh x) hy

/-- In general: Cauchy–Schwarz on [-R,R], and the tail of f. The mean of dev is 0, so twice its
positive part is enough, and that is at most f. -/
theorem spread_tail (D : Dens U f v C) (hh : 0 < h) {R : ℝ} (hR : 0 < R) :
    spread f h ≤ 2 * (h * √(2 * R) * √(∫ x, v x ^ 2) + ∫ x in {x | R < |x|}, f x) := by
  have hd := dev_int hh D.integrable
  have h0 : ∫ x, dev f h x = 0 := by
    simp only [dev]
    rw [integral_sub D.integrable (integrable_avg hh D.integrable), integral_avg hh D.integrable, sub_self]
  have hp : Integrable fun x => max (dev f h x) 0 := hd.pos_part
  have e1 : spread f h = 2 * ∫ x, max (dev f h x) 0 := by
    have : ∀ x, |dev f h x| = 2 * max (dev f h x) 0 - dev f h x := fun x => by
      rcases le_total 0 (dev f h x) with h1 | h1
      · rw [abs_of_nonneg h1, max_eq_left h1]; ring
      · rw [abs_of_nonpos h1, max_eq_right h1]; ring
    rw [spread]
    simp_rw [this]
    rw [integral_sub (hp.const_mul _) hd, h0, sub_zero, integral_const_mul]
  have hS : MeasurableSet {x : ℝ | R < |x|} := measurableSet_lt measurable_const measurable_id.abs
  rw [e1, ← integral_add_compl hS hp, add_comm]
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by norm_num)
  · have hc : {x : ℝ | R < |x|}ᶜ = Icc (-R) R := by
      ext x; simp only [mem_compl_iff, mem_ofPred_eq, not_lt, mem_Icc, abs_le]
    have hfin : volume (Icc (-R) R) ≠ ⊤ := measure_Icc_lt_top.ne
    have hm := dev_memLp hh D.h1.sq
    have hd2 : IntegrableOn (fun x => |dev f h x|) (Icc (-R) R) := hd.abs.integrableOn
    have h2 := sq_setInt_le hfin (hm.abs.restrict (Icc (-R) R))
    have h3 : ∫ x in Icc (-R) R, |dev f h x| ^ 2 ≤ h ^ 2 * ∫ x, v x ^ 2 := by
      simp only [sq_abs]
      exact (setIntegral_le_integral hm.integrable_sq (.of_forall fun _ => sq_nonneg _)).trans
        (D.h1.osc_sq D.dom hh)
    have h4 : volume.real (Icc (-R) R) = 2 * R := by
      rw [Real.volume_real_Icc_of_le (by linarith)]; ring
    rw [hc]
    refine (setIntegral_mono hp.integrableOn hd2 fun x => max_le (le_abs_self _) (abs_nonneg _)).trans ?_
    refine (abs_le_of_sq_le_sq' (b := h * √(2 * R) * √(∫ x, v x ^ 2)) ?_ (by positivity)).2
    have hA0 : 0 ≤ ∫ x, v x ^ 2 := integral_nonneg fun _ => sq_nonneg _
    rw [mul_pow, mul_pow, sq_sqrt (by positivity), sq_sqrt hA0]
    refine h2.trans ?_
    rw [h4]
    calc _ ≤ 2 * R * (h ^ 2 * ∫ x, v x ^ 2) := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = _ := by ring
  · refine setIntegral_mono hp.integrableOn D.integrable.integrableOn fun x => max_le ?_ (D.nonneg x)
    have : 0 ≤ avg f h 0 x := div_nonneg (mass_nonneg D.nonneg _) hh.le
    simp only [dev]; linarith

/-- The tail of f under the moment condition. -/
theorem tail_small (D : Dens U f v C) (hl : LogMoment f (1/2)) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ R : ℝ in atTop, ∫ x in {x | R < |x|}, f x ≤ η / √(log R) := by
  have hm (R : ℝ) : MeasurableSet {x : ℝ | R < |x|} := measurableSet_lt measurable_const measurable_id.abs
  have h1 := tendsto_setIntegral_of_antitone (μ := volume) (f := fun x => posLog |x| ^ (1/2 : ℝ) * f x)
    (s := fun R : ℝ => {x : ℝ | R < |x|}) hm
    (fun a b hab x hx => lt_of_le_of_lt hab hx) ⟨0, hl.integrableOn⟩
  have h2 : ⋂ R : ℝ, {x : ℝ | R < |x|} = ∅ := by
    ext x; simp only [mem_iInter, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_forall, not_lt]
    exact ⟨|x|, le_rfl⟩
  rw [h2, setIntegral_empty] at h1
  filter_upwards [h1.eventually_le_const hη, eventually_gt_atTop 1] with R h3 h4
  have hlR : 0 < log R := log_pos h4
  rw [le_div_iff₀ (sqrt_pos.mpr hlR), ← integral_mul_const]
  refine le_trans ?_ h3
  refine setIntegral_mono_on (D.integrable.integrableOn.mul_const _) hl.integrableOn (hm R) fun x hx => ?_
  have hx' : R < |x| := hx
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (D.nonneg x)
  rw [sqrt_eq_rpow]
  refine rpow_le_rpow hlR.le ?_ (by norm_num)
  rw [posLog_eq_log (by rw [abs_abs]; linarith)]
  exact log_le_log (by linarith) hx'.le

/-- **Near m₀.** -/
theorem spread_near (D : Dens U f v C) (hc : 0 < c) (H : Integrable v ∨ LogMoment f (1/2)) {η : ℝ}
    (hη : 0 < η) : ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, CloseTo (pr v) n m → spread f (1 / m) ≤ η / √(log n) := by
  have hA := D.energy_pos
  set k := 2 * ((slopeEnergy (pr v) / 6) ^ (1/3 : ℝ))⁻¹ with hk
  have hk0 : 0 < k := by positivity
  have key (B : ℝ) (hB : 0 ≤ B) : ∀ᶠ n : ℕ in atTop, B * (n:ℝ) ^ (-(1 / 6) : ℝ) ≤ η / 2 / √(log n) := by
    filter_upwards [eventually_log_le (1 / 2) (by norm_num : (0:ℝ) < 1 / 6)
      (show 0 < η / 2 / (B + 1) by positivity), eventually_gt_atTop 1] with n h1 h2
    have hn : (1:ℝ) < n := by exact_mod_cast h2
    have hn0 : (0:ℝ) < n := by linarith
    rw [← sqrt_eq_rpow] at h1
    rw [le_div_iff₀ (sqrt_pos.mpr (log_pos hn))]
    calc _ ≤ B * (n:ℝ) ^ (-(1 / 6) : ℝ) * (η / 2 / (B + 1) * (n:ℝ) ^ (1 / 6 : ℝ)) := by gcongr
      _ = B / (B + 1) * (η / 2) * ((n:ℝ) ^ (-(1 / 6) : ℝ) * (n:ℝ) ^ (1 / 6 : ℝ)) := by ring
      _ = B / (B + 1) * (η / 2) := by rw [← rpow_add hn0]; norm_num
      _ ≤ 1 * (η / 2) := by
        gcongr; rw [div_le_one (by linarith)]; linarith
      _ = _ := one_mul _
  rcases H with hv | hl
  · filter_upwards [nums D hc, key (k * ∫ x, |v x|) (by positivity)] with n O h1 m hm
    obtain ⟨hmm, hmi⟩ := O.close m hm
    have hm0 : (0:ℝ) < m := by exact_mod_cast (O.menu m hmm).1
    have hn1 : (1:ℝ) ≤ n := by exact_mod_cast O.one
    refine (spread_slope D (by positivity) hv).trans ?_
    have h2 := (hmi.mono (b := -(1 / 6)) hn1 (by norm_num)).2
    have hI : 0 ≤ ∫ x, |v x| := integral_nonneg fun _ => abs_nonneg _
    rw [one_div]
    have h3 := mul_le_mul_of_nonneg_right h2 hI
    have h4 : η / 2 / √(log n) ≤ η / √(log n) := by gcongr; linarith
    linarith [show k * (n:ℝ) ^ (-(1 / 6) : ℝ) * ∫ x, |v x| = k * (∫ x, |v x|) * (n:ℝ) ^ (-(1 / 6) : ℝ) by ring]
  · have hR : Tendsto (fun n : ℕ => (n:ℝ) ^ (1 / 3 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
    filter_upwards [nums D hc, key (2 * (k * √2 * √(∫ x, v x ^ 2))) (by positivity),
      hR.eventually (tail_small D hl (show 0 < η / 8 by positivity)), eventually_gt_atTop 1]
      with n O h1 h2 h3 m hm
    obtain ⟨hmm, hmi⟩ := O.close m hm
    have hm0 : (0:ℝ) < m := by exact_mod_cast (O.menu m hmm).1
    have hn : (1:ℝ) < n := by exact_mod_cast h3
    have hn0 : (0:ℝ) < n := by linarith
    refine (spread_tail D (by positivity) (R := (n:ℝ) ^ (1 / 3 : ℝ)) (by positivity)).trans ?_
    have hsl := sqrt_pos.mpr (log_pos hn)
    have e1 : √(log ((n:ℝ) ^ (1 / 3 : ℝ))) ≥ √(log n) / 2 := by
      rw [log_rpow hn0]
      refine le_sqrt_of_sq_le ?_
      rw [div_pow, sq_sqrt (log_pos hn).le]
      linarith [log_pos hn]
    have e2 : η / 8 / √(log ((n:ℝ) ^ (1 / 3 : ℝ))) ≤ η / 4 / √(log n) := by
      calc _ ≤ η / 8 / (√(log n) / 2) := by gcongr
        _ = _ := by field_simp; ring
    have e3 : 1 / (m:ℝ) * √(2 * (n:ℝ) ^ (1 / 3 : ℝ)) ≤ k * √2 * (n:ℝ) ^ (-(1 / 6) : ℝ) := by
      rw [sqrt_mul (by norm_num), sqrt_eq_rpow ((n:ℝ) ^ _), ← rpow_mul hn0.le, one_div (m:ℝ)]
      calc _ ≤ k * (n:ℝ) ^ (-(1 / 3) : ℝ) * (√2 * (n:ℝ) ^ (1 / 3 * (1 / 2) : ℝ)) := by
            gcongr; exact hmi.2
        _ = k * √2 * ((n:ℝ) ^ (-(1 / 3) : ℝ) * (n:ℝ) ^ (1 / 3 * (1 / 2) : ℝ)) := by ring
        _ = _ := by rw [← rpow_add hn0]; norm_num
    have e4 := mul_le_mul_of_nonneg_right e3 (sqrt_nonneg (∫ x, v x ^ 2))
    have e5 : η / √(log n) = η / 2 / √(log n) + 2 * (η / 4 / √(log n)) := by ring
    rw [e5]
    linarith [h2.trans e2]

end OracleCount.RegularSecond.LineSpline
