module

public import Information.SharpLowLimit
public import Information.SharpDefs
import Mathlib.Tactic

@[expose] public section

/-! # The sharp lower bound at small rates

`sharp_lower`: for every ε > 0 and all small r the profile is at least
B - √((8/9 · K · J₁ + ε) r), where B = K J is the classical constant. No description, of any
form, beats finite menus to first order. -/

open MeasureTheory ProbabilityTheory Set Real Filter
open scoped Topology NNReal ENNReal
noncomputable section
namespace OracleCount.Information
open GeneralPilot SharpRisk

variable {f : ℝ → ℝ}

theorem classicalK_pos : 0 < classicalK := by unfold classicalK; positivity

/-- Scaled width of the optimal bin at a point with density b and slope d. -/
def tw (b d : ℝ) : ℝ := (6*b/d^2)^(1/3:ℝ)

theorem tw_facts {b d : ℝ} (hb : 0 < b) (hd : d ≠ 0) : 0 < tw b d ∧ tw b d^3*d^2 = 6*b ∧
    classicalK*(b*|d|)^(2/3:ℝ)*tw b d = 3/2*b := by
  have hd2 : 0 < d^2 := by positivity
  have hd' : 0 < |d| := abs_pos.mpr hd
  have h0 : 0 < tw b d := by unfold tw; positivity
  have h3 : tw b d^3 = 6*b/d^2 := by
    unfold tw
    rw [← Real.rpow_mul_natCast (by positivity)]; norm_num
  have hP : ((b*|d|)^(2/3:ℝ))^3 = (b*|d|)^2 := by
    rw [← Real.rpow_mul_natCast (by positivity), ← Real.rpow_natCast]; norm_num
  have hK : classicalK^3 = 27/48 := by
    have : ((6:ℝ)^(1/3:ℝ))^3 = 6 := by
      rw [← Real.rpow_mul_natCast (by norm_num)]; norm_num
    unfold classicalK
    rw [div_pow, mul_pow, this]; norm_num
  refine ⟨h0, by rw [h3]; field_simp, ?_⟩
  have hl : 0 ≤ classicalK*(b*|d|)^(2/3:ℝ)*tw b d :=
    mul_nonneg (mul_nonneg classicalK_pos.le (by positivity)) h0.le
  refine (pow_left_inj₀ hl (by positivity) (n := 3) (by norm_num)).mp ?_
  rw [mul_pow, mul_pow, hK, hP, h3, mul_pow, sq_abs]
  field_simp
  norm_num

/-- Density of the classical risk without the constant. -/
def pr (f : ℝ → ℝ) (x : ℝ) : ℝ := (ext f x*|deriv f x|)^(2/3:ℝ)

/-- Points where the optimal width lies in [1/R,R]. -/
def mid (f : ℝ → ℝ) (R : ℝ) : Set ℝ := {x | 1/R ≤ tw (ext f x) (deriv f x) ∧ tw (ext f x) (deriv f x) ≤ R}

open Classical in
/-- Second-order weight: the exact constant in the good range, a crude one outside. -/
def psi (f : ℝ → ℝ) (R x : ℝ) : ℝ := if x ∈ mid f R then 2/9 else 40/3

/-- Integrand of the lower bound at tilt θ. -/
def gam (f : ℝ → ℝ) (R ε θ x : ℝ) : ℝ :=
  max (classicalK*pr f x - θ*(classicalK*(psi f R x*(ext f x*pr f x)) + ε)) 0

theorem pr_nonneg (hf : H1Density f) (x : ℝ) : 0 ≤ pr f x :=
  Real.rpow_nonneg (mul_nonneg (hf.dens.nonneg x) (abs_nonneg _)) _

/-- If the density or the slope vanishes there is nothing to prove. -/
theorem gam_zero (hf : H1Density f) {R ε θ x : ℝ} (hε : 0 ≤ ε) (hθ : 0 ≤ θ)
    (h : ext f x = 0 ∨ deriv f x = 0) : gam f R ε θ x = 0 := by
  have : pr f x = 0 := by
    unfold pr
    rcases h with h | h <;> rw [h] <;> simp
  unfold gam
  rw [this]
  exact max_eq_right (by simp; positivity)

set_option maxHeartbeats 1000000 in
/-- The value of the integrand is a lower bound for the cost of the shrinking blocks. -/
theorem gam_good (hf : H1Density f) {R ε : ℝ} (hR : 1 ≤ R) (hF : ∀ x, ext f x ≤ R) (hε : 0 < ε) :
    ∀ᶠ q : ℝ in 𝓝[>] 0, ∀ᵐ x ∂volume.restrict (Ico (0:ℝ) 1), ∀ ε' : ℝ, 0 < ε' →
      ∀ᶠ n : ℕ in atTop, ∀ l r : ℝ, 0 ≤ l → l ≤ x → x < r → r ≤ 1 → Sz (1/q^6) n l r →
        0 ≤ gam f R ε (q^4) x - ε' →
        Good f (q^4) (2*R/q^6*(1/(2*q^3))) n l r (gam f R ε (q^4) x - ε') := by
  have := hf.prob
  have hR0 : 0 < R := by linarith
  let e := ε/R
  have he : 0 < e := by positivity
  obtain ⟨η,δ,p,hη,hη1,hδ,hδ1,hp,c1,c2,c3,htune⟩ := tune R e (4/(25*R)) hR he (by positivity)
  have lin (C c : ℝ) (hc : 0 < c) : ∀ᶠ q : ℝ in 𝓝[>] 0, C*q < c :=
    (((by fun_prop : Continuous fun q : ℝ => C*q).tendsto 0).mono_left nhdsWithin_le_nhds).eventually
      (gt_mem_nhds (by simpa using hc))
  filter_upwards [htune, lin (8*R) ε hε] with q ⟨hq,hq4,hqθ,c4,c5,c6,d1,d2,d3⟩ hcr
  have hq1 : q ≤ 1 := by linarith
  set θ := q^4 with hθd
  have hθ : 0 < θ := by positivity
  set ℓ := 1/q^6 with hℓd
  have hℓ : 0 < ℓ := by positivity
  have hθR : 25/4*θ*R ≤ 1 := by
    rw [lt_div_iff₀ (by positivity)] at hqθ; linarith
  filter_upwards [ext_ae_deriv hf] with x hx ε' he'
  set b := ext f x with hbd
  set d := deriv f x with hdd
  have hb0 : 0 ≤ b := hf.dens.nonneg x
  by_cases hz : b = 0 ∨ d = 0
  · refine Eventually.of_forall fun n l r _ _ _ _ _ h0 => ?_
    rw [gam_zero hf hε.le hθ.le hz] at h0; linarith
  push Not at hz
  have hb : 0 < b := lt_of_le_of_ne hb0 (Ne.symm hz.1)
  have hbR : b ≤ R := hF x
  obtain ⟨ht,ht3,htK⟩ := tw_facts hb hz.2
  set t := tw b d with htd
  let T := classicalK*pr f x
  have hT : T*t = 3/2*b := htK
  have hK0 : 0 ≤ T := mul_nonneg classicalK_pos.le (pr_nonneg hf x)
  have valb {v : ℝ} (h0 : 0 ≤ gam f R ε θ x - ε') (hv : v = gam f R ε θ x - ε') :
      v ≤ T - θ*(psi f R x*(b*T) + ε) := by
    unfold gam at h0 hv
    rcases le_total (classicalK*pr f x - θ*(classicalK*(psi f R x*(ext f x*pr f x)) + ε)) 0 with h | h
    · rw [max_eq_right h] at h0; linarith
    · rw [max_eq_left h] at hv
      rw [hv]
      have : classicalK*(psi f R x*(ext f x*pr f x)) = psi f R x*(b*T) := by unfold T; ring
      rw [this]; linarith
  by_cases hm : x ∈ mid f R
  · have hpsi : psi f R x = 2/9 := ite_eq_left hm
    have hmt : 1/R ≤ t ∧ t ≤ R := hm
    let σ := min (1/4) (θ*e/(10*R*(12+R/q^6)))
    have hσ : 0 < σ := by unfold σ; positivity
    have hσ1 : σ ≤ 1/4 := min_le_left _ _
    have c7 : 10*σ*R*(12+R/q^6) ≤ q^4*e := by
      calc _ ≤ 10*(θ*e/(10*R*(12+R/q^6)))*R*(12+R/q^6) := by gcongr; exact min_le_right _ _
        _ = _ := by rw [← hθd]; field_simp
    filter_upwards [loc_eventually hf hx hb ht ht3 hσ hσ1 (L := 2*ℓ) (by positivity)]
      with n hn l r h1 h2 h3 h4 hsz h0
    have hloc := hn l r h1 h2 h3 h4 hsz.2
    set θ₁ := 4/(25*R)
    set Θ := θ*(θ₁/(θ₁-θ))
    have hθ₁ : 0 < θ₁ := by positivity
    have hdd : 0 < θ₁-θ := sub_pos.mpr hqθ
    have hΘ : 0 < Θ := by positivity
    have hφR : Θ*(1+η)*b ≤ θ*(1+2*η)*R := by gcongr
    have hΘ2 : Θ ≤ 2*θ := by nlinarith
    let X := widthScale n*(r-l)/t
    have hXL : X*t = widthScale n*(r-l) := by unfold X; field_simp
    have hX0 : 0 ≤ X := by
      refine div_nonneg (hℓ.le.trans hsz.1) ht.le
    have hX1 : 1/(R*q^6) ≤ X := by
      unfold X; rw [le_div_iff₀ ht]
      calc 1/(R*q^6)*t ≤ 1/(R*q^6)*R := by gcongr; exact hmt.2
        _ = ℓ := by rw [hℓd]; field_simp
        _ ≤ _ := hsz.1
    have hX2 : X ≤ 2*R/q^6 := by
      unfold X; rw [div_le_iff₀ ht]
      calc _ ≤ 2*ℓ := hsz.2
        _ = 2*R/q^6*(1/R) := by rw [hℓd]; field_simp
        _ ≤ _ := by gcongr; exact hmt.1
    obtain ⟨g,g1,g2,g3⟩ := block_fine hloc hp (θ := θ) (θ₁ := θ₁) (η := η) (δ := δ) (s₀ := q^3)
      (M := 1/(2*q^3)) hθ hqθ
      (by
        calc 25/4*θ₁*b ≤ 25/4*θ₁*R := by gcongr
          _ = 1 := by unfold θ₁; field_simp) hη (by positivity) (by positivity)
      (le_of_eq (by field_simp))
      (by
        refine hΘ2.trans ?_
        have : q^3*q ≤ q^3*(1/4) := by gcongr
        rw [hθd]; linarith) hδ.le hδ1 rfl (hφR.trans d2) (hφR.trans d3) (X := X) rfl
    refine ⟨g,g1,fun w => ⟨(g2 w).1,(g2 w).2.trans (by gcongr)⟩,fun B hB => (g3 B hB).trans ?_⟩
    refine exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left (sub_le_sub_right ?_ _) hθ.le))
    have hfv := fine_value (p := p) hb hbR hR he hη hη1 hδ.le hp hq hq1 hσ hσ1 hθd hΘ.le d1 rfl
      (hφR.trans d2) hX1 hX2 c1 c2 c3 c4 c5 c6 c7
    refine le_trans ?_ hfv
    have hv := valb h0 rfl
    rw [hpsi] at hv
    have h5 := mul_le_mul_of_nonneg_left hv (show 0 ≤ X*t by positivity)
    rw [← hXL]
    refine h5.trans ?_
    have h6 : X*t*(T - θ*(2/9*(b*T) + ε)) = X*(T*t - θ*(2/9*b*(T*t) + ε*t)) := by ring
    rw [h6, hT]
    have h7 : e ≤ ε*t := by
      calc e = ε*(1/R) := by unfold e; ring
        _ ≤ _ := by gcongr; exact hmt.1
    refine mul_le_mul_of_nonneg_left (sub_le_sub_left (mul_le_mul_of_nonneg_left ?_ hθ.le) _) hX0
    linarith
  · have hpsi : psi f R x = 40/3 := ite_eq_right hm
    let σ := min (1/4) (θ*ε*t/(20*b))
    have hσ : 0 < σ := by unfold σ; positivity
    have hσ1 : σ ≤ 1/4 := min_le_left _ _
    have c7 : 10*σ*b ≤ θ*ε*t/2 := by
      calc _ ≤ 10*(θ*ε*t/(20*b))*b := by gcongr; exact min_le_right _ _
        _ = _ := by field_simp; norm_num
    filter_upwards [loc_eventually hf hx hb ht ht3 hσ hσ1 (L := 2*ℓ) (by positivity)]
      with n hn l r h1 h2 h3 h4 hsz h0
    have hloc := hn l r h1 h2 h3 h4 hsz.2
    refine ⟨fun _ => 0,measurable_const,fun _ => ⟨le_rfl,by positivity⟩,fun B hB => ?_⟩
    simp only [sub_zero, integral_zero]
    refine (block_crude hloc hB hθ (le_trans (by gcongr) hθR)).trans ?_
    refine exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left ?_ hθ.le))
    let X := widthScale n*(r-l)/t
    have hXL : X*t = widthScale n*(r-l) := by unfold X; field_simp
    have hLpos : 0 < widthScale n*(r-l) := hℓ.trans_le hsz.1
    have hX : 0 < X := by unfold X; positivity
    have hv := valb h0 rfl
    rw [hpsi] at hv
    have h5 := mul_le_mul_of_nonneg_left hv hLpos.le
    refine h5.trans ?_
    change _ ≤ b*(X*(3/2-10*σ-20*(θ*b))-4)
    rw [← hXL]
    have h6 : X*t*(T - θ*(40/3*(b*T) + ε)) = X*(T*t - θ*(40/3*b*(T*t) + ε*t)) := by ring
    rw [h6, hT]
    have h7 : 4*b ≤ X*(θ*ε*t/2) := by
      have k1 : ℓ*(θ*ε/2) ≤ (X*t)*(θ*ε/2) := by rw [hXL]; gcongr; exact hsz.1
      have k2 : 4*R ≤ ℓ*(θ*ε/2) := by
        have : ℓ*(θ*ε/2) = ε/(2*q^2) := by rw [hℓd,hθd]; field_simp
        rw [this, le_div_iff₀ (by positivity)]
        have h10 := mul_le_mul_of_nonneg_left (pow_le_of_le_one hq.le hq1 two_ne_zero)
          (show 0 ≤ 8*R by positivity)
        linarith
      linarith
    have h8 := mul_le_mul_of_nonneg_left c7 hX.le
    linarith

theorem pr_int (hf : H1Density f) : IntervalIntegrable (pr f) volume 0 1 := by
  refine (riskDensity_integrable hf).congr fun x hx => ?_
  rw [uIoc_of_le zero_le_one] at hx
  simp only [pr, ext_eq (Ioc_subset_Icc_self hx)]

theorem pr_meas (hf : H1Density f) : Measurable (pr f) :=
  (hf.dens.cont.measurable.mul (continuous_abs.measurable.comp (measurable_deriv f))).pow_const _

theorem mid_meas (hf : H1Density f) (R : ℝ) : MeasurableSet (mid f R) := by
  have : Measurable fun x => tw (ext f x) (deriv f x) :=
    ((hf.dens.cont.measurable.const_mul 6).div ((measurable_deriv f).pow_const 2)).pow_const _
  exact measurableSet_Icc.preimage this

theorem psi_meas (hf : H1Density f) (R : ℝ) : Measurable (psi f R) :=
  Measurable.ite (mid_meas hf R) measurable_const measurable_const

theorem psi_bd (f : ℝ → ℝ) (R x : ℝ) : 0 ≤ psi f R x ∧ psi f R x ≤ 40/3 := by
  unfold psi; split_ifs <;> norm_num

/-- The integral of the lower bound. -/
theorem gam_integral (hf : H1Density f) {F : ℝ} (hF : ∀ x, ext f x ≤ F) {ε : ℝ} (hε : 0 < ε) :
    ∃ R₀ : ℝ, ∀ R ≥ R₀, ∀ θ, 0 ≤ θ → IntervalIntegrable (gam f R ε θ) volume 0 1 ∧
      baseline f - θ*(2/9*classicalK*J1 f + 2*ε) ≤ ∫ x in (0:ℝ)..1, gam f R ε θ x := by
  let h (x : ℝ) : ℝ := ext f x*pr f x
  have hK := classicalK_pos
  have hm : Measurable h := hf.dens.cont.measurable.mul (pr_meas hf)
  have h0 (x) : 0 ≤ h x := mul_nonneg (hf.dens.nonneg x) (pr_nonneg hf x)
  have hi : IntervalIntegrable h volume 0 1 := by
    refine ((pr_int hf).const_mul F).mono_fun hm.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    have h1 : h x ≤ F*pr f x := mul_le_mul_of_nonneg_right (hF x) (pr_nonneg hf x)
    simp only
    rw [Real.norm_of_nonneg (h0 x), Real.norm_of_nonneg ((h0 x).trans h1)]
    exact h1
  have hψm (R) : Measurable fun x => psi f R x*h x := (psi_meas hf R).mul hm
  have hψb (R x) : ‖psi f R x*h x‖ ≤ 40/3*h x := by
    rw [Real.norm_of_nonneg (mul_nonneg (psi_bd f R x).1 (h0 x))]
    exact mul_le_mul_of_nonneg_right (psi_bd f R x).2 (h0 x)
  have hψi (R) : IntervalIntegrable (fun x => psi f R x*h x) volume 0 1 :=
    (hi.const_mul (40/3)).mono_fun (hψm R).aestronglyMeasurable (ae_of_all _ fun x =>
      (hψb R x).trans (Real.le_norm_self _))
  have hJ1 : ∫ x in (0:ℝ)..1, h x = J1 f := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le zero_le_one] at hx
    simp only [h, pr, ext_eq hx]
    have hf0 := hf.nonneg x hx
    rw [Real.mul_rpow hf0 (abs_nonneg _), ← mul_assoc]
    congr 1
    rcases hf0.eq_or_lt with h | h
    · rw [← h, Real.zero_rpow (by norm_num)]; simp
    · nth_rewrite 1 [← Real.rpow_one (f x)]
      rw [← Real.rpow_add h]; norm_num
  have hJ : ∫ x in (0:ℝ)..1, pr f x = J f := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le zero_le_one] at hx
    simp only [pr, ext_eq hx]
  have lim : Tendsto (fun R => ∫ x in (0:ℝ)..1, psi f R x*h x) atTop
      (𝓝 (∫ x in (0:ℝ)..1, 2/9*h x)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun x => 40/3*h x)
      (Eventually.of_forall fun R => (hψm R).aestronglyMeasurable)
      (Eventually.of_forall fun R => ae_of_all _ fun x _ => hψb R x) (hi.const_mul _)
      (ae_of_all _ fun x _ => ?_)
    by_cases hz : ext f x = 0 ∨ deriv f x = 0
    · have : h x = 0 := by
        simp only [h, pr]
        rcases hz with hz | hz <;> rw [hz] <;> simp
      simp [this]
    push Not at hz
    have ht := (tw_facts (lt_of_le_of_ne (hf.dens.nonneg x) (Ne.symm hz.1)) hz.2).1
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (tw (ext f x) (deriv f x)),
      eventually_ge_atTop (1/tw (ext f x) (deriv f x))] with R h1 h2
    have : x ∈ mid f R := ⟨(one_div_le (ht.trans_le h1) ht).mpr h2, h1⟩
    simp only [psi, ite_eq_left this]
  rw [intervalIntegral.integral_const_mul, hJ1] at lim
  obtain ⟨R₀,hR₀⟩ := eventually_atTop.mp ((lim.const_mul classicalK).eventually
    (ge_mem_nhds (lt_add_of_pos_right _ hε)))
  refine ⟨R₀,fun R hR θ hθ => ?_⟩
  let g (x : ℝ) : ℝ := classicalK*pr f x - θ*(classicalK*(psi f R x*h x) + ε)
  have i1 := (pr_int hf).const_mul classicalK
  have i2 : IntervalIntegrable (fun x => θ*(classicalK*(psi f R x*h x) + ε)) volume 0 1 :=
    (((hψi R).const_mul classicalK).add intervalIntegrable_const).const_mul θ
  have hg : IntervalIntegrable g volume 0 1 := i1.sub i2
  have hγ : IntervalIntegrable (gam f R ε θ) volume 0 1 := by
    refine hg.mono_fun ?_ (ae_of_all _ fun x => ?_)
    · exact ((((pr_meas hf).const_mul _).sub (((hψm R).const_mul _).add_const ε |>.const_mul θ)).max
        measurable_const).aestronglyMeasurable
    · change ‖max (g x) 0‖ ≤ ‖g x‖
      rw [Real.norm_of_nonneg (le_max_right _ _)]
      exact max_le (Real.le_norm_self _) (norm_nonneg _)
  refine ⟨hγ, le_trans ?_ (intervalIntegral.integral_mono_on zero_le_one hg hγ fun x _ =>
    le_max_left _ _)⟩
  have e1 : ∫ x in (0:ℝ)..1, g x = classicalK*J f -
      θ*(classicalK*(∫ x in (0:ℝ)..1, psi f R x*h x) + ε) := by
    unfold g
    rw [intervalIntegral.integral_sub i1 i2, intervalIntegral.integral_const_mul, hJ,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_add
        ((hψi R).const_mul classicalK) intervalIntegrable_const, intervalIntegral.integral_const_mul]
    simp
  rw [e1]
  have := mul_le_mul_of_nonneg_left (hR₀ R hR) hθ
  unfold baseline
  linarith

theorem J1_nonneg (hf : H1Density f) : 0 ≤ J1 f :=
  intervalIntegral.integral_nonneg zero_le_one fun x hx =>
    mul_nonneg (Real.rpow_nonneg (hf.nonneg x hx) _) (Real.rpow_nonneg (abs_nonneg _) _)

/-- **The sharp lower bound.** -/
theorem sharp_lower (hf : H1Density f) {ε : ℝ} (hε : 0 < ε) :
    ∃ r₀ > 0, ∀ r, 0 < r → r < r₀ → baseline f - √((8/9*classicalK*J1 f + ε)*r) ≤ D f r := by
  obtain ⟨F,hF⟩ := (isCompact_Icc.image_of_continuousOn (h1_cont hf)).bddAbove
  have hF' : ∀ x ∈ Icc (0:ℝ) 1, f x ≤ F := fun x hx => hF (mem_image_of_mem f hx)
  have hFe (x) : ext f x ≤ F := hF' _ (clip_mem x)
  obtain ⟨R₀,hR₀⟩ := gam_integral hf hFe (ε := ε/8) (by positivity)
  let R := max R₀ (max 1 F)
  have hR1 : 1 ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  have hRF : F ≤ R := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨q₀,hq₀,hq⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (gam_good hf hR1 (fun x => (hFe x).trans hRF) (ε := ε/8) (by positivity))
  have hq₀' : 0 < q₀ := hq₀
  set c := 2/9*classicalK*J1 f + 2*(ε/8)
  have hc : 0 < c := by
    have := mul_nonneg classicalK_pos.le (J1_nonneg hf)
    unfold c; linarith
  refine ⟨c*q₀^8,by positivity,fun r hr hr0 => ?_⟩
  let θ := √(r/c)
  have hθ : 0 < θ := Real.sqrt_pos.mpr (by positivity)
  have hθ2 : θ^2 = r/c := Real.sq_sqrt (by positivity)
  let q := √√θ
  have hqpos : 0 < q := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hθ)
  have hq4 : q^4 = θ := by
    have h1 : q^2 = √θ := Real.sq_sqrt (Real.sqrt_nonneg _)
    calc q^4 = (q^2)^2 := by ring
      _ = θ := by rw [h1, Real.sq_sqrt hθ.le]
  have hqq : q < q₀ := by
    refine lt_of_pow_lt_pow_left₀ 8 hq₀'.le ?_
    calc q^8 = (q^4)^2 := by ring
      _ = r/c := by rw [hq4, hθ2]
      _ < q₀^8 := by rw [div_lt_iff₀ hc]; linarith
  have good := hq ⟨hqpos,hqq⟩
  simp only [mem_setOf_eq, hq4] at good
  obtain ⟨hγ,hγI⟩ := hR₀ R (le_max_left _ _) θ hθ.le
  have hsq : √((8/9*classicalK*J1 f + ε)*r) = θ*c + r/θ := by
    have h1 : r = θ^2*c := by rw [hθ2]; field_simp
    have h2 : (8/9*classicalK*J1 f + ε)*r = (2*(θ*c))^2 := by
      have : 8/9*classicalK*J1 f + ε = 4*c := by unfold c; ring
      rw [this, h1]; ring
    rw [h2, Real.sqrt_sq (by positivity), h1]; field_simp; norm_num
  rw [hsq]
  refine le_csInf ⟨_,menu_subset hf (baseline_mem hf hr.le)⟩ fun L hL => ?_
  have := tilt_limit hf hF' hθ (K := 2*R/q^6*(1/(2*q^3))) (by positivity) (ℓ := 1/q^6)
    (by positivity) hγ (fun x => le_max_right _ _) good hL
  linarith

end OracleCount.Information
