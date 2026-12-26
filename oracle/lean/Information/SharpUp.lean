module

public import Information.SharpDefs
public import Information.SharpUpModel
public import Information.SharpUpLabel
public import Information.Main
import Mathlib.Tactic

@[expose] public section

/-! # The upper half of the sharp constant at small rates

`sharp_upper`: finite menus with n^(1/3) r nats have limiting risk at most
`baseline f` - (1-ε) √(8/9 K J₁ r) for all small r. -/

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace OracleCount.Information
open SharpRisk GeneralPilot
variable {f g : ℝ → ℝ}

theorem target_nonneg (a : ℝ) {b : ℝ} (hb : 0 ≤ b) : 0 ≤ target a b := by
  unfold target classicalK; positivity

theorem target_integrable (hD : Dens f g) : Integrable (fun x => target (g x) (f x)) unitVol := by
  obtain ⟨hf,hg,_⟩ := density_facts hD
  have hgm : AEStronglyMeasurable g unitVol := (hD.int 0 1).1.aestronglyMeasurable
  refine ((hg.div_const 12).add hf).mono' ?_ (ae_of_all _ fun x => ?_)
  · refine aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun T : ℕ => fun x => modelFixed (g x) (f x) T) (fun T => ?_)
      (ae_of_all _ fun x => modelFixed_tendsto (g x) (hD.nonneg x))
    exact ((continuous_modelFixed T).measurable.comp_aemeasurable
      (hgm.aemeasurable.prodMk hf.1.aemeasurable)).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (target_nonneg _ (hD.nonneg x))]
    exact (target_le_modelFixed (a := g x) (hD.nonneg x) one_pos).trans
      ((le_abs_self _).trans (modelFixed_bound (g x) (hD.nonneg x) 1))

theorem weight_nonneg (hD : Dens f g) (x : ℝ) : 0 ≤ weight (g x) (f x) :=
  mul_nonneg (by norm_num) (mul_nonneg (hD.nonneg x) (target_nonneg _ (hD.nonneg x)))

theorem weight_integrable (hD : Dens f g) :
    Integrable (fun x => weight (g x) (f x)) unitVol := by
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    hD.cont.continuousOn
  have hmem : ∀ᵐ x ∂unitVol, x ∈ Ioc (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioc
  exact ((target_integrable hD).bdd_mul hD.cont.aestronglyMeasurable
    (hmem.mono fun x hx => hC x (Ioc_subset_Icc_self hx))).const_mul (2/3)

/-- Gain of a labelled family, in the limit of long blocks. -/
theorem lab_gain {ε : ℝ} (hε1 : ε < 1) {des : ∀ ν : ℕ, ℕ → Layout ν}
    (h0 : ∀ ν, des ν 0 = oneLayout ν) (h1 : ∀ ν B, des ν (2*B+1) = gridLayout ν B)
    (h2 : ∀ ν, ∃ D Q M₀ : ℕ, 0 < D ∧ ∀ M ≥ M₀, ∀ (a b : ℝ) (T : ℕ), 0 ≤ b →
      (des ν (2*M+2)).risk a b T ≤
        a^2*(T:ℝ)^3/(12*((D:ℝ)*M)^2) + b*((D:ℝ)*M + Q - gainC ε ν*√((D:ℝ)*M)))
    (hD : Dens f g) {lab : ℝ → ℕ} (hm : Measurable lab) {B : ℕ} (hB : ∀ x, lab x ≤ B)
    (hl : ∀ᵐ x ∂unitVol, ∀ᶠ y in 𝓝 x, lab y = lab x) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ T : ℕ in atTop,
      (∫ x, labRisk des (layouts T) (lab x) (g x) (f x) T ∂unitVol)/T ≤
        ∫ x, target (g x) (f x) ∂unitVol + (2 + ∫ x, g x^2 ∂unitVol)/T -
          (∫ x, gainC ε (lab x)*√(weight (g x) (f x)) ∂unitVol - η)/√T := by
  obtain ⟨hf,hg,hf1⟩ := density_facts hD
  have hti := target_integrable hD
  have hwi := weight_integrable hD
  have hC0 (ν : ℕ) : 0 ≤ gainC ε ν := by
    have := emax_nonneg ν
    unfold gainC
    exact mul_nonneg (by linarith) (by positivity)
  let φ (x : ℝ) : ℝ := gainC ε (lab x)*√(weight (g x) (f x))
  have hφ0 (x) : 0 ≤ φ x := mul_nonneg (hC0 _) (Real.sqrt_nonneg _)
  let E : ℝ := ∑ k ∈ Finset.range (B+1), gainC ε k
  have hE (x) : gainC ε (lab x) ≤ E :=
    Finset.single_le_sum (f := gainC ε) (fun k _ => hC0 k)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le (hB x)))
  have hφi : Integrable φ unitVol := by
    refine (((integrable_const 1).add hwi).const_mul E).mono'
      (((measurable_from_nat (f := gainC ε)).comp hm).aestronglyMeasurable.mul
        (Real.continuous_sqrt.comp_aestronglyMeasurable hwi.1)) (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (hφ0 x)]
    have hw := weight_nonneg hD x
    have : √(weight (g x) (f x)) ≤ 1 + weight (g x) (f x) := by
      nlinarith [Real.sq_sqrt hw, sq_nonneg (√(weight (g x) (f x)) - 1),
        Real.sqrt_nonneg (weight (g x) (f x))]
    exact mul_le_mul (hE x) this (Real.sqrt_nonneg _) ((hC0 _).trans (hE x))
  let s (T : ℕ) (x : ℝ) : ℝ := slack des T (lab x) (g x) (f x)
  have hri (T : ℕ) (hT : 0 < T) := (lab_average (des := des) (R := layouts T) hD hT h0 hl).2
  have i1 (T : ℕ) : Integrable (fun x => 2*f x/(T:ℝ)) unitVol := (hf.const_mul 2).div_const _
  have i2 (T : ℕ) : Integrable (fun x => g x^2/(12*(T:ℝ)^2)) unitVol := hg.div_const _
  have i3 (T : ℕ) : Integrable (fun x => target (g x) (f x) + 2*f x/T) unitVol := hti.add (i1 T)
  have i4 (T : ℕ) : Integrable (fun x => target (g x) (f x) + 2*f x/T + g x^2/(12*(T:ℝ)^2))
    unitVol := (i3 T).add (i2 T)
  have hsi (T : ℕ) (hT : 0 < T) : Integrable (s T) unitVol :=
    ((i4 T).sub ((hri T hT).div_const _)).const_mul _
  have hse (T : ℕ) (hT : 0 < T) : ∫ x, s T x ∂unitVol =
      √(T:ℝ)*(∫ x, target (g x) (f x) ∂unitVol + 2/T + (∫ x, g x^2 ∂unitVol)/(12*(T:ℝ)^2) -
        (∫ x, labRisk des (layouts T) (lab x) (g x) (f x) T ∂unitVol)/T) := by
    simp only [s, slack]
    rw [integral_const_mul, integral_sub (i4 T) ((hri T hT).div_const _), integral_add (i3 T) (i2 T),
      integral_add hti (i1 T), integral_div, integral_div, integral_div, integral_const_mul, hf1,
      mul_one]
  have hlim : Tendsto (fun T : ℕ => ∫ x, min (s (T+1) x) (φ x) ∂unitVol) atTop
      (𝓝 (∫ x, φ x ∂unitVol)) := by
    refine tendsto_integral_of_dominated_convergence φ
      (fun T => ((hsi _ T.succ_pos).inf hφi).aestronglyMeasurable) hφi
      (fun T => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
    · rw [Real.norm_of_nonneg (le_min (slack_nonneg h1 _ _ (hD.nonneg x) T.succ_pos) (hφ0 x))]
      exact min_le_right _ _
    · rw [Metric.tendsto_atTop]
      intro δ hδ
      obtain ⟨T₀,hT₀⟩ := eventually_atTop.mp
        (slack_ge hε1 h1 (h2 (lab x)) (g x) (hD.nonneg x) (half_pos hδ))
      refine ⟨T₀, fun T hT => ?_⟩
      have h3 : φ x - δ/2 ≤ s (T+1) x := hT₀ (T+1) (by omega)
      rw [Real.dist_eq, abs_lt]
      constructor
      · have : φ x - δ/2 ≤ min (s (T+1) x) (φ x) := le_min h3 (by linarith)
        linarith
      · linarith [min_le_right (s (T+1) x) (φ x)]
  have hev := (tendsto_add_atTop_iff_nat (f := fun T => ∫ x, min (s T x) (φ x) ∂unitVol) 1).mp hlim
  filter_upwards [eventually_gt_atTop 0,
    hev.eventually_const_lt (by linarith : ∫ x, φ x ∂unitVol - η < ∫ x, φ x ∂unitVol)] with T hT h3
  have hT' : (1:ℝ) ≤ T := by exact_mod_cast hT
  have hs : 0 < √(T:ℝ) := Real.sqrt_pos.mpr (by linarith)
  have h4 := h3.le.trans (integral_mono ((hsi T hT).inf hφi) (hsi T hT) fun x => min_le_left _ _)
  rw [hse T hT, ← div_le_iff₀' hs] at h4
  have h5 : 0 ≤ ∫ x, g x^2 ∂unitVol := integral_nonneg fun _ => sq_nonneg _
  have h6 : (∫ x, g x^2 ∂unitVol)/(12*(T:ℝ)^2) ≤ (∫ x, g x^2 ∂unitVol)/T :=
    div_le_div_of_nonneg_left h5 (by linarith) (by nlinarith)
  rw [add_div]
  change _ ≤ _ - (∫ x, φ x ∂unitVol - η)/√(T:ℝ)
  linarith

theorem sharp_menu (hD : Dens f g) (hI : 0 < ∫ x, weight (g x) (f x) ∂unitVol) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ r₀ > 0, ∀ r, 0 < r → r < r₀ → ∀ᶠ n in atTop, menuBound f n (widthScale n*r)
      (∫ x, target (g x) (f x) ∂unitVol -
        (1-ε)*√(4/3*(∫ x, weight (g x) (f x) ∂unitVol)*r)) := by
  let I := ∫ x, weight (g x) (f x) ∂unitVol
  change 0 < I at hI
  let A := 2 + ∫ x, g x^2 ∂unitVol
  have hA : 0 < A := by
    have : 0 ≤ ∫ x, g x^2 ∂unitVol := integral_nonneg fun _ => sq_nonneg _
    simp only [A]; linarith
  let e := min ε 1/8
  have he : 0 < e := by simp only [e]; positivity
  have he1 : e ≤ 1/8 := by simp only [e]; linarith [min_le_right ε 1]
  have he2 : 8*e ≤ ε := by simp only [e]; linarith [min_le_left ε 1]
  obtain ⟨des,h0,h1,h2⟩ := exists_layouts he (by linarith)
  obtain ⟨L,hL,lab,hm,⟨B,hB⟩,hl,hlog,hgain⟩ :=
    choose_labels (weight_integrable hD) (weight_nonneg hD) hI he (by linarith)
  let X := √(4/3*I*L)
  have hX : 0 < X := Real.sqrt_pos.mpr (by positivity)
  have he3 : 0 < 1-e := by linarith
  obtain ⟨T₀,hT₀⟩ := eventually_atTop.mp (lab_gain (by linarith) h0 h1 h2 hD hm hB hl
    (show 0 < e*((1-e)^4*X) by positivity))
  -- the threshold
  have ht0 : Tendsto (fun r : ℝ => √r) (𝓝[>] 0) (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto 0)
    rw [Real.sqrt_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hid : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hev := (ht0.eventually_lt_const (show 0 < e*√(4/3*I)*L/A by positivity)).and
    ((hid.eventually_lt_const (show 0 < L/((T₀:ℝ)+1) by positivity)).and
      (hid.eventually_lt_const (show 0 < e*L/2 by positivity)))
  obtain ⟨r₀,hr₀,hr⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hev
  refine ⟨r₀,hr₀,fun r hr1 hr2 => ?_⟩
  obtain ⟨k1,k2,k3⟩ := hr ⟨hr1,hr2⟩
  let T := ⌊L/r⌋₊+1
  have t1 : L/r < T := by exact_mod_cast Nat.lt_floor_add_one (L/r)
  have t2 : (T:ℝ) ≤ L/r+1 := by
    simp only [T]; push_cast; gcongr; exact Nat.floor_le (by positivity)
  have hT0 : (0:ℝ) < T := lt_trans (by positivity) t1
  have hT : 0 < T := by exact_mod_cast hT0
  have hTT : T₀ ≤ T := by
    have : (T₀:ℝ)+1 < L/r := (lt_div_comm₀ hr1 (by positivity)).mp k2
    exact_mod_cast (by linarith : (T₀:ℝ) ≤ T)
  have hg := hT₀ T hTT
  let G := ∫ x, gainC e (lab x)*√(weight (g x) (f x)) ∂unitVol
  have hG : (1-e)^4*X ≤ G := hgain
  let Y := √(4/3*I*r)
  have hY : 0 < Y := Real.sqrt_pos.mpr (by positivity)
  -- one over the root of T
  have t3 : (1-e)*Y*√(T:ℝ) ≤ X := by
    simp only [X, Y]
    rw [mul_assoc, ← Real.sqrt_mul (by positivity)]
    refine Real.le_sqrt_of_sq_le ?_
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    have a1 : r*T ≤ L + r := by
      have := mul_le_mul_of_nonneg_left t2 hr1.le
      rwa [mul_add, mul_div_cancel₀ _ hr1.ne', mul_one] at this
    have a2 : (1-e)^2*(L+r) ≤ L := by
      have c1 : (1-e)^2 ≤ 1-e := by nlinarith
      calc (1-e)^2*(L+r) ≤ (1-e)*(L+e*L/2) := by gcongr
        _ = L - e*L/2 - e^2*L/2 := by ring
        _ ≤ L := by linarith [mul_pos he hL, mul_pos (pow_pos he 2) hL]
    calc (1-e)^2*(4/3*I*r*T) = 4/3*I*((1-e)^2*(r*T)) := by ring
      _ ≤ 4/3*I*((1-e)^2*(L+r)) := by gcongr
      _ ≤ 4/3*I*L := by gcongr
  have hs : 0 < √(T:ℝ) := Real.sqrt_pos.mpr hT0
  have t4 : (1-e)^6*Y ≤ (G - e*((1-e)^4*X))/√T := by
    rw [le_div_iff₀ hs]
    have b1 := mul_le_mul_of_nonneg_left t3 (by positivity : 0 ≤ (1-e)^5)
    calc (1-e)^6*Y*√T = (1-e)^5*((1-e)*Y*√T) := by ring
      _ ≤ (1-e)^5*X := b1
      _ = (1-e)^4*X - e*((1-e)^4*X) := by ring
      _ ≤ _ := by linarith
  have t5 : A/T < e*Y := by
    have b1 : A/T ≤ A*r/L := by
      rw [div_le_div_iff₀ hT0 hL, mul_assoc]
      have := (div_lt_iff₀ hr1).mp t1
      exact mul_le_mul_of_nonneg_left (by linarith) hA.le
    have b2 : Y = √(4/3*I)*√r := Real.sqrt_mul (by positivity) _
    have b3 : 0 < √r := Real.sqrt_pos.mpr hr1
    have b4 := mul_lt_mul_of_pos_right k1 b3
    rw [lt_div_iff₀ hA] at k1
    refine b1.trans_lt ?_
    rw [div_lt_iff₀ hL, b2]
    have b5 := mul_lt_mul_of_pos_right k1 b3
    have b6 : √r*√r = r := Real.mul_self_sqrt hr1.le
    calc A*r = √r*A*√r := by rw [← b6]; ring_nf; rw [Real.sqrt_sq b3.le]
      _ < _ := b5
      _ = _ := by ring
  have t6 : 1-6*e ≤ (1-e)^6 := by
    have := one_add_mul_le_pow (a := -e) (by linarith) 6
    push_cast at this
    calc _ = 1 + 6*(-e) := by ring
      _ ≤ _ := this
      _ = _ := by ring
  refine lab_limit (des := des) (R := layouts T) hD hT h0 hB hl ?_ ?_
  · rw [div_lt_iff₀ hT0]
    have := (div_lt_iff₀ hr1).mp t1
    linarith
  · refine hg.trans_lt ?_
    change _ + A/T - (G - _)/√(T:ℝ) < _ - (1-ε)*Y
    have := mul_le_mul_of_nonneg_right t6 hY.le
    have : (1-ε)*Y ≤ (1-7*e)*Y := mul_le_mul_of_nonneg_right (by linarith) hY.le
    linarith

theorem weight_ext (hf : H1Density f) :
    ∫ x, weight ((Ioc (0:ℝ) 1).indicator (deriv f) x) (ext f x) ∂unitVol =
      2/3*(classicalK*J1 f) := by
  rw [J1, intervalIntegral.integral_of_le zero_le_one, ← integral_const_mul, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
  have h0 := hf.nonneg x (Ioc_subset_Icc_self hx)
  have e : ext f x = f x := ext_eq (Ioc_subset_Icc_self hx)
  simp only [indicator_of_mem hx, e, weight, target]
  rw [Real.mul_rpow h0 (abs_nonneg _)]
  have : f x^(5/3:ℝ) = f x * f x^(2/3:ℝ) := by
    rw [show (5/3:ℝ) = 1+2/3 by norm_num, Real.rpow_add_of_nonneg h0 (by norm_num) (by norm_num),
      Real.rpow_one]
  rw [this]; ring

theorem target_ext (f : ℝ → ℝ) :
    ∫ x, target ((Ioc (0:ℝ) 1).indicator (deriv f) x) (ext f x) ∂unitVol = baseline f := by
  have hJ : (∫ x, (ext f x * |(Ioc (0:ℝ) 1).indicator (deriv f) x|)^(2/3:ℝ) ∂unitVol) = J f := by
    rw [J, ← ext_integral f, intervalIntegral.integral_of_le zero_le_one]
    rfl
  simp only [target]
  rw [integral_const_mul, hJ, baseline]

theorem weight_pos (hf : H1Density f) (hj : 0 < J f) :
    0 < ∫ x, weight ((Ioc (0:ℝ) 1).indicator (deriv f) x) (ext f x) ∂unitVol := by
  have hD := hf.dens
  refine (integral_nonneg (weight_nonneg hD)).lt_of_ne fun h => ?_
  have hz := (integral_eq_zero_iff_of_nonneg (weight_nonneg hD) (weight_integrable hD)).mp h.symm
  have hb : ∫ x, target ((Ioc (0:ℝ) 1).indicator (deriv f) x) (ext f x) ∂unitVol = 0 := by
    refine integral_eq_zero_of_ae (hz.mono fun x hx => ?_)
    simp only [weight, Pi.zero_apply] at hx ⊢
    rcases mul_eq_zero.mp ((mul_eq_zero.mp hx).resolve_left (by norm_num)) with h | h
    · rw [h]; simp [target]
    · exact h
  rw [target_ext, baseline] at hb
  have : 0 < classicalK := by unfold classicalK; positivity
  exact (mul_pos this hj).ne' hb

/-- The upper half of the sharp constant. -/
theorem sharp_upper (hf : H1Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ r₀ > 0, ∀ r, 0 < r → r < r₀ →
      Dmenu f r ≤ baseline f - (1-ε) * √(8/9 * classicalK * J1 f * r) := by
  obtain ⟨r₀,hr₀,h⟩ := sharp_menu hf.dens (weight_pos hf (J_pos hf hne)) hε
  refine ⟨r₀,hr₀,fun r hr hr' => ?_⟩
  have h1 := h r hr hr'
  rw [target_ext, weight_ext hf,
    show 4/3*(2/3*(classicalK*J1 f))*r = 8/9 * classicalK * J1 f * r by ring] at h1
  refine csInf_le (menu_lower_set hf) fun ε' he => ?_
  filter_upwards [h1] with n hn
  exact menu_mono (unextend hf hn le_rfl) (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right he.le)
    (by unfold widthScale; positivity)) (le_add_of_nonneg_right he.le)

end OracleCount.Information
