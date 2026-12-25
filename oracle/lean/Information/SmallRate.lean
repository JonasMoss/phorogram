module

public import Information.DuoMenu
public import Information.Rate
public import Information.Main
import Mathlib.Tactic

@[expose] public section

/-! # The gain at small rates is at least of order √r

`small_rate`: for every nonuniform density in H¹ there is c > 0 such that for small r
finite menus with n^(1/3) r nats have limiting risk at most `baseline f` - c √r.
The menu spends one bit on each block of length T of order 1/r, on the choice between a grid
and the same grid shifted by half a bin. -/

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace OracleCount.Information
open SharpRisk GeneralPilot
variable {f g : ℝ → ℝ}

/-- A set of positive measure where density and slope are bounded below and above. -/
theorem good_set (hD : Dens f g) (hJ : 0 < ∫ x, (f x * |g x|)^(2/3:ℝ) ∂unitVol) :
    ∃ M : ℝ, 1 ≤ M ∧ 0 < unitVol {x | 1/M ≤ |g x| ∧ |g x| ≤ M ∧ 1/M ≤ f x ∧ f x ≤ M} := by
  by_contra! h
  let S (k : ℕ) := {x | 1/((k:ℝ)+1) ≤ |g x| ∧ |g x| ≤ (k:ℝ)+1 ∧ 1/((k:ℝ)+1) ≤ f x ∧ f x ≤ (k:ℝ)+1}
  have h0 : unitVol (⋃ k, S k) = 0 := measure_iUnion_null fun k =>
    le_antisymm (h ((k:ℝ)+1) (by linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)])) bot_le
  refine hJ.ne' (integral_eq_zero_of_ae ?_)
  have h1 : ∀ᵐ x ∂unitVol, x ∉ ⋃ k, S k := measure_eq_zero_iff_ae_notMem.mp h0
  filter_upwards [h1] with x hx
  have hx' : f x * |g x| = 0 := by
    by_contra hne
    have hfx : 0 < f x := lt_of_le_of_ne (hD.nonneg x) fun e => hne (by rw [← e, zero_mul])
    have hgx : 0 < |g x| := lt_of_le_of_ne (abs_nonneg _) fun e => hne (by rw [← e, mul_zero])
    obtain ⟨k,hk⟩ := exists_nat_ge (max (max (1/|g x|) |g x|) (max (1/f x) (f x)))
    simp only [max_le_iff] at hk
    obtain ⟨⟨a1,a2⟩,a3,a4⟩ := hk
    refine hx (mem_iUnion.mpr ⟨k,?_,by linarith,?_,by linarith⟩)
    · rw [div_le_comm₀ (by positivity) hgx]; linarith
    · rw [div_le_comm₀ (by positivity) hfx]; linarith
  simp [hx']

/-- The gain in the limit is at least of order T^(-1/2). -/
theorem duo_gain (hD : Dens f g) (hJ : 0 < ∫ x, (f x * |g x|)^(2/3:ℝ) ∂unitVol) :
    ∃ c > 0, ∀ᶠ T : ℕ in atTop, (∫ x, duoModel (g x) (f x) T ∂unitVol) / T ≤
      classicalK * (∫ x, (f x * |g x|)^(2/3:ℝ) ∂unitVol) - c*(√T/T) := by
  obtain ⟨M,hM,hpos⟩ := good_set hD hJ
  have hM0 : 0 < M := by linarith
  let S := {x | 1/M ≤ |g x| ∧ |g x| ≤ M ∧ 1/M ≤ f x ∧ f x ≤ M}
  have hgm : AEStronglyMeasurable g unitVol := (hD.int 0 1).1.aestronglyMeasurable
  have hfm : AEStronglyMeasurable f unitVol := hD.cont.aestronglyMeasurable
  have hS : NullMeasurableSet S unitVol := by
    have h1 := nullMeasurableSet_le (aemeasurable_const (b := 1/M)) (continuous_abs.measurable.comp_aemeasurable hgm.aemeasurable)
    have h2 := nullMeasurableSet_le (continuous_abs.measurable.comp_aemeasurable hgm.aemeasurable) (aemeasurable_const (b := M))
    have h3 := nullMeasurableSet_le (aemeasurable_const (b := 1/M)) hfm.aemeasurable
    have h4 := nullMeasurableSet_le hfm.aemeasurable (aemeasurable_const (b := M))
    exact h1.inter (h2.inter (h3.inter h4))
  let s := unitVol.real S
  have hs : 0 < s := ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)
  have hf : Integrable f unitVol := (hD.cont.intervalIntegrable 0 1).1
  have hg : Integrable (fun x => g x ^ 2) unitVol := (hD.sq 0 1).1
  have hf1 : ∫ x, f x ∂unitVol = 1 := by
    have h1 := hD.mass
    rwa [intervalIntegral.integral_of_le zero_le_one] at h1
  have hti : Integrable (fun x => target (g x) (f x)) unitVol := by
    refine ((hg.div_const 12).add hf).mono' ?_ (ae_of_all _ fun x => ?_)
    · refine aestronglyMeasurable_of_tendsto_ae atTop
        (f := fun T : ℕ => fun x => modelFixed (g x) (f x) T) (fun T => ?_)
        (ae_of_all _ fun x => modelFixed_tendsto (g x) (hD.nonneg x))
      exact ((continuous_modelFixed T).measurable.comp_aemeasurable
        (hgm.aemeasurable.prodMk hfm.aemeasurable)).aestronglyMeasurable
    · have h0 : 0 ≤ target (g x) (f x) := by
        have := hD.nonneg x
        unfold target classicalK; positivity
      rw [Real.norm_of_nonneg h0]
      have h := (target_le_modelFixed (a := g x) (hD.nonneg x) one_pos).trans
        ((le_abs_self _).trans (modelFixed_bound (g x) (hD.nonneg x) 1))
      exact h
  let c := duoC/(6*M^2)*s
  have hd := duoC_pos
  have hc : 0 < c := by unfold c; positivity
  let I := ∫ x, g x ^ 2 ∂unitVol
  refine ⟨c/2, half_pos hc, ?_⟩
  have hsmall : ∀ᶠ T : ℕ in atTop, 2 + I ≤ c/2*√(T:ℝ) := by
    have h := (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul_atTop
      (half_pos hc)
    exact h.eventually_ge_atTop _
  filter_upwards [eventually_gt_atTop 0, hsmall,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop (2*M^3)] with T hT hT1 hT2
  have hT' : (1:ℝ) ≤ T := by exact_mod_cast hT
  have hT0 : (0:ℝ) < T := by linarith
  let q := duoC/(6*M^2)*(√T/T)
  let U := fun x => target (g x) (f x) + 2*f x/T + g x^2/(12*T^2) - S.indicator (fun _ => q) x
  have i1 : Integrable (fun x => 2*f x/(T:ℝ)) unitVol := (hf.const_mul 2).div_const _
  have i2 : Integrable (fun x => g x^2/(12*(T:ℝ)^2)) unitVol := hg.div_const _
  have i3 : Integrable (S.indicator fun _ => q) unitVol := (integrable_const q).indicator₀ hS
  have hU : Integrable U unitVol := ((hti.fun_add i1).fun_add i2).sub i3
  have hle : ∀ x, duoModel (g x) (f x) T / T ≤ U x := fun x => by
    by_cases hx : x ∈ S
    · have h := duoModel_gain hM hx.1 hx.2.1 hx.2.2.1 hx.2.2.2 hT2
      simp only [U, indicator_of_mem hx]
      exact h
    · have h := duoModel_round (g x) (hD.nonneg x) hT
      simp only [U, indicator_of_notMem hx, sub_zero]
      exact h
  have hint := integral_mono_of_nonneg (ae_of_all unitVol fun x =>
    div_nonneg (duoModel_nonneg (g x) (hD.nonneg x) T) hT0.le) hU (ae_of_all _ hle)
  rw [integral_div] at hint
  refine hint.trans ?_
  have e : ∫ x, U x ∂unitVol = classicalK * (∫ x, (f x * |g x|)^(2/3:ℝ) ∂unitVol) +
      2/T + I/(12*T^2) - s*q := by
    simp only [U]
    rw [integral_sub ((hti.fun_add i1).fun_add i2) i3, integral_add (hti.fun_add i1) i2,
      integral_add hti i1, integral_div, integral_div, integral_const_mul, hf1,
      integral_indicator₀ hS, setIntegral_const]
    simp only [target, integral_const_mul, smul_eq_mul, mul_one]
    rfl
  rw [e]
  have hI : 0 ≤ I := integral_nonneg fun x => sq_nonneg _
  have h1 : I/(12*(T:ℝ)^2) ≤ I/T := div_le_div_of_nonneg_left hI hT0 (by nlinarith)
  have h2 : 2/(T:ℝ) + I/T ≤ c/2*(√T/T) := by
    rw [← add_div, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hT1 hT0.le
  have h3 : s*q = c*(√T/T) := by unfold q c; ring
  linarith

/-- Menus with n^(1/3) r nats save at least order √r, for each small rate r. -/
theorem small_rate_menu (hf : H1Density f) (hj : 0 < J f) :
    ∃ c > 0, ∃ r₀ > 0, ∀ r, 0 < r → r < r₀ →
      ∀ᶠ n in atTop, menuBound f n (widthScale n*r) (baseline f - c*√r) := by
  have hJ : (∫ x, (ext f x * |(Ioc (0:ℝ) 1).indicator (deriv f) x|)^(2/3:ℝ) ∂unitVol) = J f := by
    rw [J, ← ext_integral f, intervalIntegral.integral_of_le zero_le_one]
    rfl
  obtain ⟨c,hc,h⟩ := duo_gain hf.dens (hJ.symm ▸ hj)
  rw [hJ] at h
  obtain ⟨T₀,hT₀⟩ := eventually_atTop.mp h
  refine ⟨c/2, half_pos hc, 1/((T₀:ℝ)+1), by positivity, fun r hr hr0 => ?_⟩
  have hr1 : r ≤ 1 := hr0.le.trans (by
    rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg T₀ : (0:ℝ) ≤ T₀)])
  let T := ⌈1/r⌉₊
  have hT1 : 1/r ≤ T := Nat.le_ceil _
  have hT2 : (T:ℝ) < 1/r + 1 := Nat.ceil_lt_add_one (by positivity)
  have hT0 : (0:ℝ) < T := lt_of_lt_of_le (by positivity) hT1
  have hT : 0 < T := by exact_mod_cast hT0
  have hTT : T₀ ≤ T := by
    have h1 : (T₀:ℝ)+1 < 1/r := (lt_div_comm₀ hr (by positivity)).mp hr0
    exact_mod_cast (by linarith : (T₀:ℝ) ≤ T)
  have hgain := hT₀ T hTT
  have hT3 : (T:ℝ) ≤ 2/r := by
    have h1 : 1 ≤ 1/r := (one_le_div hr).mpr hr1
    have : 2/r = 1/r + 1/r := by ring
    linarith
  -- √T/T = 1/√T exceeds √r/2
  have hroot : √r/2 < √T/T := by
    have h1 : √(T:ℝ)/T = 1/√T := by
      rw [div_eq_div_iff hT0.ne' (by positivity), Real.mul_self_sqrt hT0.le, one_mul]
    rw [h1, lt_div_iff₀ (by positivity), div_mul_eq_mul_div, div_lt_iff₀ two_pos,
      ← Real.sqrt_mul hr.le, one_mul]
    have h2 : r*T ≤ 2 := by rw [mul_comm]; exact (le_div_iff₀ hr).mp hT3
    calc √(r*T) ≤ √2 := Real.sqrt_le_sqrt h2
      _ < 2 := by rw [Real.sqrt_lt' two_pos]; norm_num
  have hlim : (∫ x, duoModel ((Ioc (0:ℝ) 1).indicator (deriv f) x) (ext f x) T ∂unitVol) / T <
      baseline f - c/2*√r := by
    have := mul_lt_mul_of_pos_left hroot hc
    unfold baseline
    linarith
  have hb : 1/(T:ℝ)*Real.log 2 < r := by
    have h1 : 1/(T:ℝ) ≤ r := (one_div_le hT0 hr).mpr hT1
    have h2 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
    have h3 : 0 < Real.log 2 := Real.log_pos one_lt_two
    nlinarith
  filter_upwards [eventually_gt_atTop 0, (duo_limit hf.dens hT).eventually_lt_const hlim,
    ((blocks_ratio T).mul_const (Real.log 2)).eventually_lt_const hb] with n hn h1 h2
  have hw : 0 < widthScale n := by unfold widthScale; positivity
  refine menu_mono (unextend hf (duo_menuBound hf.dens hT hn) h1.le) ?_ le_rfl
  change (blocks T n:ℝ)/widthScale n * Real.log 2 < r at h2
  rw [div_mul_eq_mul_div, div_lt_iff₀ hw] at h2
  linarith

/-- Both profiles leave the classical constant at least as fast as √r. -/
theorem small_rate (hf : H1Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) :
    ∃ c > 0, ∃ r₀ > 0, ∀ r, 0 < r → r < r₀ →
      D f r ≤ baseline f - c*√r ∧ Dmenu f r ≤ baseline f - c*√r := by
  obtain ⟨c,hc,r₀,hr₀,h⟩ := small_rate_menu hf (J_pos hf hne)
  refine ⟨c,hc,r₀,hr₀,fun r hr hr' => ?_⟩
  have hm : Dmenu f r ≤ baseline f - c*√r := by
    refine csInf_le (menu_lower_set hf) fun ε he => ?_
    filter_upwards [h r hr hr'] with n hn
    exact menu_mono hn (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right he.le)
      (by unfold widthScale; positivity)) (le_add_of_nonneg_right he.le)
  exact ⟨(sandwich hf hr.le).2.1.trans hm, hm⟩

end OracleCount.Information
