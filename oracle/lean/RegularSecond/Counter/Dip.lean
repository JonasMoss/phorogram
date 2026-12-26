module
public import RegularSecond.Counter.Defs
public import RegularSecond.Values.Wave
public import RegularSecond.Counter.RegularTail
public import RegularSecond.Values.Chain

/-! # A resonant wave creates a unique dip in the risk -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Counter
open Values
variable {g h : ℝ → ℝ} {N m n : ℕ}

private def moment (b : ℝ) (N m : ℕ) :=
  ∑ j ∈ Finset.range m, ∫ x in ucell m j,
    (x - ((j:ℝ) + 1/2) / m) * wave b (2*N) x

private theorem moment_other (b : ℝ) (hN : 0 < N) (hw : Win N m) (hne : m ≠ N) :
    moment b N m = 0 := by
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have hm' : (0:ℝ) < m := by exact_mod_cast hw.1
  obtain ⟨w1, w2⟩ := hw.bounds
  set t := π * N / m with ht
  have hs : sin t ≠ 0 := by
    intro h0
    obtain ⟨z, hz⟩ := sin_eq_zero_iff.mp h0
    have h1 : (z:ℝ) * m = N := by
      have : (z:ℝ) * π * m = π * N := by rw [hz, ht]; field_simp
      have h2 : π * ((z:ℝ) * m) = π * N := by linarith
      exact mul_left_cancel₀ pi_ne_zero h2
    have z1 : (0:ℝ) < z := by
      by_contra hc
      have : (z:ℝ) * m ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hc) hm'.le
      linarith
    have z2 : (z:ℝ) < 2 := by
      by_contra hc
      have : 2 * (m:ℝ) ≤ z * m := by gcongr; exact not_lt.mp hc
      linarith
    have z3 : 0 < z := by exact_mod_cast z1
    have z4 : z < 2 := by exact_mod_cast z2
    have z5 : z = 1 := by omega
    rw [z5] at h1
    exact hne (by exact_mod_cast (by simpa using h1 : (m:ℝ) = N))
  have h1 : sin (2 * t * m) = 0 := by
    rw [show 2 * t * m = ((2 * N : ℕ) : ℝ) * π by rw [ht]; push_cast; field_simp]
    exact sin_nat_mul_pi _
  have h2 := sum_cos_zero t m hs h1

  obtain ⟨J, -, hJ⟩ := wave_moment b (2*N) hw.1
  have et : π * ((2*N:ℕ):ℝ) / m = 2*t := by rw [ht]; push_cast; ring
  simp only [moment, hJ, et, ← Finset.sum_mul, ← Finset.mul_sum, h2, mul_zero, zero_mul]

private theorem moment_self (b : ℝ) (hN : 0 < N) :
    moment b N N = -b / (2 * π * N) := by
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  have e (j : ℕ) : (∫ x in ucell N j, wave b (2*N) x) = 0 := by
    rw [wave_bin b (by omega) hN, cos_step,
      show π * ((2*N:ℕ):ℝ) / N / 2 = π by push_cast; field_simp, sin_pi]
    ring
  have hw := continuous_wave b (2*N)
  have hi : IntegrableOn (fun x => x * wave b (2*N) x) (Ioc 0 1) :=
    (continuous_id.mul hw).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have he : moment b N N = ∫ x in (0:ℝ)..1, x * wave b (2*N) x := by
    rw [moment, intervalIntegral.integral_of_le zero_le_one, ← sum_ucell hN hi]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hsub := ucell_subset hN (Finset.mem_range.mp hj)
    have hj' : IntegrableOn (wave b (2*N)) (ucell N j) := hw.integrableOn_Icc.mono_set (hsub.trans Ioc_subset_Icc_self)
    simp_rw [sub_mul]
    rw [integral_sub (hi.mono_set hsub) (hj'.const_mul _), integral_const_mul, e, mul_zero, sub_zero]
  let t := π * ((2*N:ℕ):ℝ)
  have ht : 0 < t := by unfold t; positivity
  have hd (x : ℝ) : HasDerivAt (fun y => b / t * (sin (t*y) / t - y * cos (t*y)))
      (x * wave b (2*N) x) x := by
    have hx : HasDerivAt (fun y => t*y) t x := by simpa using (hasDerivAt_id x).const_mul t
    refine (((hx.sin.div_const t).sub ((hasDerivAt_id' x).mul hx.cos)).const_mul (b/t)).congr_deriv ?_
    change _ = x * (b * sin (t*x))
    field_simp
    ring
  have et : t = (N:ℝ) * (2*π) := by unfold t; push_cast; ring
  rw [he, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    ((continuous_id.mul hw).intervalIntegrable _ _)]
  simp only [mul_one, mul_zero, sin_zero, cos_zero, zero_div, sub_zero,
    et, show sin ((N:ℝ)*(2*π)) = 0 by rw [show (N:ℝ)*(2*π) = ((2*N:ℕ):ℝ)*π by push_cast; ring]; exact sin_nat_mul_pi _, cos_nat_mul_two_pi]
  field_simp
  ring

private theorem cross_approx (H : Good g) (hg : ∀ x, |g x - 1/4| ≤ 1/4096)
    {L b : ℝ} (hL0 : 0 ≤ L) (hL : ∀ x y, |g x - g y| ≤ L * |x-y|)
    (hb : 0 ≤ b) (hN : 0 < N) (hLN : 4096 * L ≤ N) (hw : Win N m) :
    |cross (dens g) (wave b (2*N)) m - 1/4 * moment b N m| ≤ b / N / 512 := by
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  have hm : (0:ℝ) < m := by exact_mod_cast hw.1
  have hl : (N:ℝ) ≤ 2*m := by linarith [hw.bounds.1]
  have cw := continuous_wave b (2*N)
  rw [cross, moment, Finset.mul_sum, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ _j ∈ Finset.range m, (b / N / 512) / m := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)
      have hj' := Finset.mem_range.mp hj
      have hS := (ucell_subset hw.1 hj').trans Ioc_subset_Icc_self
      let c := ((j:ℝ) + 1/2) / m
      have i1 : IntegrableOn (fun x => (dens g x - m * pr (dens g) m j) * wave b (2*N) x) (ucell m j) :=
        ((H.unitH1.continuousOn.sub continuousOn_const).mul cw.continuousOn).integrableOn_Icc.mono_set hS
      have i2 : IntegrableOn (fun x => (x - c) * wave b (2*N) x) (ucell m j) :=
        (Continuous.integrableOn_Icc (by fun_prop) (a := 0) (b := 1)).mono_set hS
      rw [← integral_const_mul, ← integral_sub i1 (i2.const_mul _)]
      refine abs_ucell_le hw.1 j fun x hx => ?_
      have hx' := (mem_ucell m j x).mp hx
      have hxc : |x - c| ≤ 1 / m := by
        unfold c
        rw [abs_le]
        constructor <;> field_simp at hx' ⊢ <;> linarith
      have h1 := near_line H hL0 hL hw.1 hj' hx
      have h2 : |(g c - 1/4) * (x-c)| ≤ 1/4096 * (1/m:ℝ) := by
        rw [abs_mul]; exact mul_le_mul (hg c) hxc (by positivity) (by norm_num)
      have h3 : L / (m:ℝ)^2 ≤ 1/2048 * (1/m:ℝ) := by field_simp; linarith
      have h4 : 1/1024 * (1/m:ℝ) ≤ 1 / N / 512 := by field_simp; linarith
      have h5 : |dens g x - m * pr (dens g) m j - 1/4 * (x - c)| ≤ 1 / N / 512 := by
        rw [show dens g x - m * pr (dens g) m j - 1/4 * (x-c) =
          (dens g x - m * pr (dens g) m j - g c * (x-c)) + (g c - 1/4)*(x-c) by ring]
        refine (abs_add_le _ _).trans ((add_le_add h1 h2).trans ?_)
        linarith [show 0 < 1/(m:ℝ) by positivity]
      rw [← mul_assoc, ← sub_mul, abs_mul]
      have h6 : |wave b (2*N) x| ≤ b := by
        rw [wave, abs_mul, abs_of_nonneg hb]; exact mul_le_of_le_one_right hb (abs_sin_le_one _)
      exact (mul_le_mul h5 h6 (by positivity) (by positivity)).trans (le_of_eq (by ring))
    _ = _ := by simp; field_simp

private theorem proj_bound (b : ℝ) (hb : 0 ≤ b) (N : ℕ) (hm : 0 < m) :
    proj (wave b N) m ≤ b^2 := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  unfold proj
  calc
    _ ≤ (m:ℝ) * ∑ _j ∈ Finset.range m, (b / m)^2 := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) hm'.le
      rw [← sq_abs]
      gcongr
      apply abs_ucell_le hm
      intro x _
      rw [wave, abs_mul, abs_of_nonneg hb]; exact mul_le_of_le_one_right hb (abs_sin_le_one _)
    _ = _ := by simp; field_simp


/-- A wave beats any prescribed multiple of the hindsight scale, even
after allowing for the earlier waves and rounding the sample size. -/
theorem dip (H : Good g) (hg : ∀ x, |g x - 1/4| ≤ 1/4096)
    {δ : ℝ} (_hd : 0 < δ) : ∀ᶠ N : ℕ in atTop, Adm (g + wk N) →
    Low (g + wk N) δ N (size (slopeEnergy g) N) := by
  obtain ⟨C, hC, hB⟩ := rough_base H
  obtain ⟨L, hL0, hL⟩ := H.lip
  have ht := (tendsto_sqrt_atTop.comp (tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))))
  filter_upwards [ht.eventually_ge_atTop (128*(1/δ+2*C)),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (4096 * L),
    env_tendsto.eventually_le_const (show (0:ℝ) < 1/128 by norm_num),
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1, eventually_ge_atTop 2] with N ht hLN he hl hN H' m hw hne
  change 128 * (1/δ + 2*C) ≤ √(log N) at ht
  change 1 ≤ log (N:ℝ) at hl
  have hn : (0:ℝ) < N := by positivity
  have hb : 0 ≤ amp N := div_nonneg (by linarith) (by positivity)
  have ha : amp N * N ≤ 1/128 := by
    apply le_trans _ he
    rw [amp, show (3/2:ℝ) = 1+1/2 by norm_num, rpow_add hn, rpow_one, ← sqrt_eq_rpow, env]
    field_simp; linarith
  have hs : amp N / N = √(log N) * Values.scale N := by
    rw [amp, show (3/2:ℝ) = 1+1/2 by norm_num, rpow_add hn, rpow_one, ← sqrt_eq_rpow,
      Values.scale, sqrt_mul hn.le, ← mul_div_assoc, mul_left_comm, mul_self_sqrt (by linarith : 0 ≤ log N)]
    rw [show (N:ℝ)^3 = N * (N:ℝ) * (√N*√N) by rw [mul_self_sqrt hn.le]; ring]
    field_simp
  have hsc := scale_pos hN
  have h1 : Values.scale N / δ + 2 * (C * (√N / N ^ 3)) ≤ amp N / N / 128 := by
    have hsc' : √(N:ℝ) / N ^ 3 ≤ Values.scale N := by
      unfold Values.scale; gcongr; exact le_mul_of_one_le_right hn.le hl
    rw [hs, div_eq_mul_one_div (Values.scale N) δ]
    linarith [mul_le_mul_of_nonneg_right ht hsc.le, mul_le_mul_of_nonneg_left hsc' hC.le]
  have h2 : amp N ^ 2 ≤ amp N / N / 128 := by
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left ha hb]
  have h3 : amp N / N / 32 ≤ 1/4 * (amp N / (2 * π * N)) := by
    have hp := pi_pos
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left pi_lt_four.le hb]
  have hwN : Win N N := ⟨by omega, by simp⟩
  have a1 := (abs_le.mp (hB N N hwN.1 hwN)).2
  have a2 := (abs_le.mp (hB N m hwN.1 hw)).1
  have a3 := lead_ge H.energy hwN.1 (Nat.cast_pos.mpr hw.1 : (0:ℝ) < m)
  rw [lead_self hwN.1] at a1
  have a4 := (abs_le.mp (cross_approx H hg hL0 hL hb hwN.1 hLN hwN)).2
  have a5 := (abs_le.mp (cross_approx H hg hL0 hL hb hwN.1 hLN hw)).1
  rw [moment_self _ hwN.1, neg_div] at a4
  rw [moment_other _ hwN.1 hw hne] at a5
  have hc : Continuous (wk N) := by unfold wk waveSlope; fun_prop
  have ep : Values.prim (wk N) = wave (amp N) (2*N) := funext (prim_wave _ _)
  change rough (fun x => g x + wk N x) _ _ + _ ≤ rough (fun x => g x + wk N x) _ _
  rw [rough_add H hc H' hwN.1, rough_add H hc H' hw.1, ep]
  linarith only [h1,h2,h3,a1,a2,a3,a4,a5,proj_nonneg (wave (amp N) (2*N)) N,
    proj_bound _ hb (2*N) hw.1, show 0 ≤ amp N / N by positivity]

end OracleCount.RegularSecond.Counter
