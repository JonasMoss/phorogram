module
public import NearZero.PriceRow
public import Penalised.FastSlopeSumPriceExample
import Mathlib.Tactic

/-! The sharp price for a density bounded away from zero fails for the density 2x. -/
noncomputable section
@[expose] public section
namespace OracleCount.NearZero
open Set MeasureTheory Penalised Real Filter Topology
open Penalised.Extreme.Fast (criterion penalty powerLoss powerDev mixHeight gap countScale)
open Penalised.Extreme.Fast.SlopeSumPriceExample (width regime)
open Penalised.Extreme.Fast.AttainedFamily (Family scaledGap riskAt best prices prices_nn)
open Penalised.Extreme.Fast.MarkedBase (mix)
open scoped Classical

variable {n : ℕ} {X : Fin n → ℝ} {D : Bins} {w t p p' ε δ : ℝ}

theorem loss_nn (hε : 0 < ε) (hε1 : ε ≤ 1) (hD : Valid w D) :
    0 ≤ powerLoss 0 ε (ext ramp) X D := by
  refine Finset.sum_nonneg fun e he => ?_
  have h0 := hD.1.proper e he
  refine intervalIntegral.integral_nonneg h0.2.1.le fun x hx => ?_
  have h1 : 0 ≤ ext ramp x := ramp_h1.dens.nonneg x
  have h2 : 0 < mixHeight ε (sampleHeight X e.1 e.2) := by
    have := mul_nonneg (sub_nonneg.mpr hε1) (height_nn X h0.2.1.le)
    unfold mixHeight; linarith
  rcases h1.eq_or_lt with h|h
  · rw [← h]
    simp only [powerDev,Extreme.Fast.Bias.residual,Extreme.Fast.Bias.phi,Extreme.Fast.Bias.psi,ite_true]
    simp only [zero_mul,mul_zero]
    nlinarith
  · exact Extreme.Fast.dev_nn h h2

/-- A small change of the price changes no score by much. -/
theorem near_price (hw : 0 < w) (hpp : p ≤ p') (hD : NearMax w δ (criterion 1 p X) D) :
    NearMax w (δ+(p'-p)/w^2) (criterion 1 p' X) D := by
  have e (C : Bins) : criterion 1 p' X C = criterion 1 p X C-(p'-p)*penalty 1 X C := by
    unfold criterion; ring
  have h0 (C) (hC : Valid w C) : 0 ≤ penalty 1 X C := Finset.sum_nonneg fun b hb =>
    mul_nonneg (rpow_nonneg (height_nn X (hC.1.proper b hb).2.1.le) _)
      (sub_nonneg.mpr (mass_bounds X _ _).2)
  have h1 : penalty 1 X D ≤ 1/w^2 := by
    have h2 : penalty 1 X D ≤ D.card•(1/w) := Finset.sum_le_card_nsmul _ _ _ fun b hb => by
      rw [rpow_one]
      refine (mul_le_of_le_one_right (height_nn X (hD.valid.1.proper b hb).2.1.le)
        (by linarith [(mass_bounds X b.1 b.2).1])).trans ?_
      exact div_le_div₀ zero_le_one (mass_bounds X _ _).2 hw (hD.valid.2 b hb)
    refine h2.trans ?_
    rw [nsmul_eq_mul,mul_one_div,div_le_div_iff₀ hw (by positivity)]
    nlinarith [hD.valid.card_mul_le]
  refine ⟨hD.valid,fun C hC => ?_⟩
  rw [e,e]
  have h3 := hD.bound C hC
  have h4 := mul_nonneg (sub_nonneg.mpr hpp) (h0 C hC)
  have h5 := mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hpp)
  rw [mul_one_div] at h5
  linarith

theorem near_mono (h : NearMax w δ (criterion 1 p X) D) {δ' : ℝ} (hd : δ ≤ δ') :
    NearMax w δ' (criterion 1 p X) D := ⟨h.valid,fun C hC => (h.bound C hC).trans (by linarith)⟩

theorem log_pow_small (a : ℝ) {b : ℝ} (hb : 0 < b) (K : ℝ) :
    Tendsto (fun n : ℕ => K*((log n)^a*(n:ℝ)^(-b))) atTop (𝓝 0) := by
  have h := ((isLittleO_log_rpow_rpow_atTop a hb).tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul K
  rw [mul_zero] at h
  refine h.congr fun n => ?_
  simp only [Function.comp_def]
  rw [rpow_neg (Nat.cast_nonneg n),div_eq_mul_inv]

theorem gap_width (hn : 0 < n) : gap width n = log n/3 := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rw [gap,width,← rpow_sub hn',log_rpow hn']; ring

/-- The conditions of `price_row` hold for large samples. -/
theorem sizes {Z : ℕ → ℝ} {C : ℝ} (hZ : ∀ᶠ n in atTop, 0 ≤ Z n) (hC : ∀ᶠ n : ℕ in atTop, Z n ≤ C*log n) :
    ∀ᶠ n : ℕ in atTop, ∃ F G : (Fin n → ℝ) → Bins, Coded F ∧ Coded G ∧
      (∀ X, NearMax (width n) (3/4) (criterion 1 (Z n) X) (F X)) ∧
      (∀ X, NearMax (width n) (3/4) (criterion 1 (Z n) X) (G X)) ∧
      ((n:ℝ)^(-(1/3):ℝ)*(gap width n)^(-(1/12):ℝ))^2/48 ≤
        (∫ X, powerLoss 0 (1/n) (ext ramp) X (F X) ∂iidLaw (densLaw ramp) n) -
          ∫ X, powerLoss 0 (1/n) (ext ramp) X (G X) ∂iidLaw (densLaw ramp) n := by
  have hLt : Tendsto (fun n : ℕ => (log (n:ℝ)/3)^(-(1/4):ℝ)*5184) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => log (n:ℝ)/3) atTop atTop :=
      (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const (by norm_num)
    simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/4)).comp h1).mul_const 5184
  filter_upwards [hZ,hC,eventually_gt_atTop 0,
    (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 3,
    (log_pow_small (1/12) (b := 1/6) (by norm_num) 1).eventually_le_const
      (show (0:ℝ) < 1/1000 by norm_num),
    (log_pow_small (13/12) (b := 1/12) (by norm_num) (7*|C|)).eventually_le_const
      (show (0:ℝ) < 1/4 by norm_num),
    hLt.eventually_le_const (show (0:ℝ) < 1/8 by norm_num),
    (log_pow_small 0 (b := 1/6) (by norm_num) 865).eventually_le_const (show (0:ℝ) < 1/8 by norm_num),
    (log_pow_small (1/6) (b := 1/3) (by norm_num) 16000000).eventually_le_const
      (show (0:ℝ) < 1/8 by norm_num),
    (log_pow_small 0 (b := 1/3) (by norm_num) 4).eventually_le_const one_pos]
    with n z0 z1 hn hl s1 s2 s3 s4 s5 s6
  change 3 ≤ log (n:ℝ) at hl
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  rw [gap_width hn]
  set x := log (n:ℝ)
  have hL1 : 1 ≤ x/3 := by linarith
  have hL0 : 0 < x/3 := by linarith
  have hx0 : 0 < x := by linarith
  set N := fun a : ℝ => (n:ℝ)^a with hN
  have N0 (a) : 0 < N a := rpow_pos_of_pos hn' a
  have Nm (a b) : N a*N b = N (a+b) := (rpow_add hn' a b).symm
  set M := fun a : ℝ => (x/3)^a with hM
  have M0 (a) : 0 < M a := rpow_pos_of_pos hL0 a
  have Mm (a b) : M a*M b = M (a+b) := (rpow_add hL0 a b).symm
  have M1 : M 0 = 1 := rpow_zero _
  have N1 : N 0 = 1 := rpow_zero _
  have Nn : N 1 = n := rpow_one _
  have Mle (a : ℝ) (ha : 0 ≤ a) : M a ≤ x^a := rpow_le_rpow hL0.le (by linarith) ha
  have Mneg : M (-(1/12)) ≤ 1 := rpow_le_one_of_one_le_of_nonpos hL1 (by norm_num)
  have ew : width n = N (-(1/2)) := rfl
  rw [ew]
  change ∃ F G, _ ∧ _ ∧ _ ∧ _ ∧ (N (-(1/3))*M (-(1/12)))^2/48 ≤ _
  set t := N (-(1/3))*M (-(1/12)) with ht
  have ht0 : 0 < t := mul_pos (N0 _) (M0 _)
  have hw0 := N0 (-(1/2))
  have htn : t ≤ N (-(1/3)) := mul_le_of_le_one_right (N0 _).le Mneg
  -- the width against t
  have hwt : N (-(1/2)) ≤ t/1000 := by
    have e1 : N (-(1/2)) = t*(M (1/12)*N (-(1/6))) := by
      rw [ht,show N (-(1/3))*M (-(1/12))*(M (1/12)*N (-(1/6))) =
        (N (-(1/3))*N (-(1/6)))*(M (-(1/12))*M (1/12)) by ring,Nm,Mm]
      norm_num [M1]
    have e2 : M (1/12)*N (-(1/6)) ≤ 1/1000 := by
      refine (mul_le_mul_of_nonneg_right (Mle _ (by norm_num)) (N0 _).le).trans ?_
      rw [one_mul] at s1; exact s1
    calc
      _ = t*(M (1/12)*N (-(1/6))) := e1
      _ ≤ t*(1/1000) := mul_le_mul_of_nonneg_left e2 ht0.le
      _ = _ := by ring
  have ht4 : 4*t ≤ 1 := by
    rw [rpow_zero,one_mul] at s6
    exact (mul_le_mul_of_nonneg_left htn (by norm_num)).trans s6
  have hσ : 0 < N (-(3/2))/24 := by have := N0 (-(3/2)); positivity
  have hnt : 1/(n:ℝ) ≤ t/1000 := by
    refine le_trans ?_ hwt
    rw [one_div,← rpow_neg_one]
    exact rpow_le_rpow_of_exponent_le hn1 (by norm_num)
  refine price_row (σ := N (-(3/2))/24) (η := N (-(5/12))) hn hw0 hwt ht4 z0 hσ (N0 _) hnt ?_ ?_
  · have e1 : (n:ℝ)*(6/N (-(1/2))*(N (-(3/2))/24)) = 1/4 := by
      have : (n:ℝ)*N (-(3/2)) = N (-(1/2)) := by rw [← Nn,Nm]; norm_num
      have h3 := hw0.ne'
      rw [show (n:ℝ)*(6/N (-(1/2))*(N (-(3/2))/24)) = (n:ℝ)*N (-(3/2))/N (-(1/2))/4 by ring,this,
        div_self h3]
    have e2 : √(3*(N (-(3/2))/24))/N (-(1/2)) ≤ N (-(1/12)) := by
      rw [div_le_iff₀ hw0]
      refine (sqrt_le_sqrt (show 3*(N (-(3/2))/24) ≤ N (-(3/4))^2 from ?_)).trans ?_
      · rw [sq,Nm]
        have := N0 (-(3/2))
        norm_num at this ⊢; linarith
      · rw [sqrt_sq (N0 _).le,Nm]
        exact rpow_le_rpow_of_exponent_le hn1 (by norm_num)
    have e3 : N (-(5/12))/t = N (-(1/12))*M (1/12) := by
      rw [div_eq_iff ht0.ne',ht,show N (-(1/12))*M (1/12)*(N (-(1/3))*M (-(1/12))) =
        (N (-(1/12))*N (-(1/3)))*(M (1/12)*M (-(1/12))) by ring,Nm,Mm]
      norm_num [M1]
    have e4 : t ≤ N (-(1/12)) := htn.trans (rpow_le_rpow_of_exponent_le hn1 (by norm_num))
    have e5 : 1 ≤ M (1/12) := one_le_rpow hL1 (by norm_num)
    have e6 : 4*(√(3*(N (-(3/2))/24))/N (-(1/2)))+2*t+N (-(5/12))/t ≤ 7*(N (-(1/12))*M (1/12)) := by
      rw [e3]
      have := mul_le_mul_of_nonneg_left e5 (N0 (-(1/12))).le
      linarith
    have e7 : Z n*(4*(√(3*(N (-(3/2))/24))/N (-(1/2)))+2*t+N (-(5/12))/t) ≤ 1/4 := by
      have h1 : Z n ≤ |C| * x := z1.trans (mul_le_mul_of_nonneg_right (le_abs_self C) hx0.le)
      refine (mul_le_mul h1 e6 (by positivity) (by positivity)).trans (le_trans ?_ s2)
      have h2 := Mle (1/12) (by norm_num)
      have h3 : x^(13/12:ℝ) = x*x^(1/12:ℝ) := by
        rw [← rpow_one_add' hx0.le (by norm_num)]; norm_num
      rw [h3]
      calc
        |C| * x*(7*(N (-(1/12))*M (1/12))) ≤ |C| * x*(7*(N (-(1/12))*x^(1/12:ℝ))) := by
          have := (N0 (-(1/12))).le
          gcongr
        _ = _ := by simp only [hN]; ring
    linarith
  · have t2 : t^2 = N (-(2/3))*M (-(1/6)) := by
      rw [ht,mul_pow,sq,sq,Nm,Mm]; norm_num
    have t3 : t^3 = N (-1)*M (-(1/4)) := by
      rw [pow_succ,t2,ht,show N (-(2/3))*M (-(1/6))*(N (-(1/3))*M (-(1/12))) =
        (N (-(2/3))*N (-(1/3)))*(M (-(1/6))*M (-(1/12))) by ring,Nm,Mm]; norm_num
    have hinv (a) : (N a)⁻¹ = N (-a) := (rpow_neg hn'.le a).symm
    have hMinv (a) : (M a)⁻¹ = M (-a) := (rpow_neg hL0.le a).symm
    have r1 : (216*(t^3*N (-(1/2)))+36*(t^2/n))/(N (-(3/2))/24) ≤ M (-(1/4))*5184+864*N (-(1/6)) := by
      have h1 : M (-(1/6)) ≤ 1 := rpow_le_one_of_one_le_of_nonpos hL1 (by norm_num)
      have h2 : (216*(t^3*N (-(1/2)))+36*(t^2/n))/(N (-(3/2))/24) =
          M (-(1/4))*5184+864*(N (-(1/6))*M (-(1/6))) := by
        rw [t2,t3,← Nn,div_eq_mul_inv _ (N 1),hinv,div_div_eq_mul_div,div_eq_iff (N0 _).ne']
        have a1 : N (-1)*N (-(1/2)) = N (-(3/2)) := by rw [Nm]; norm_num
        have a2 : N (-(2/3))*N (-1) = N (-(1/6))*N (-(3/2)) := by rw [Nm,Nm]; norm_num
        linear_combination 5184*M (-(1/4))*a1+864*M (-(1/6))*a2
      rw [h2]
      have := mul_le_of_le_one_right (N0 (-(1/6))).le h1
      linarith
    have r2 : (1/(n:ℝ))/N (-(5/12))^2 = N (-(1/6)) := by
      rw [← Nn,one_div,hinv,sq,Nm,div_eq_mul_inv,hinv,Nm]; norm_num
    have r3 : 4*((2*t)^2/n/(t^2/1000)^2) = 16000000*(N (-(1/3))*M (1/6)) := by
      have h1 : 4*((2*t)^2/n/(t^2/1000)^2) = 16000000*((n:ℝ)⁻¹*(t^2)⁻¹) := by field_simp; ring
      rw [h1,t2,mul_inv,hinv,hMinv,← Nn,hinv,← mul_assoc (N (-1)),Nm]; norm_num
    rw [r2,r3]
    have q1 := Mle (1/6) (by norm_num)
    have q2 := mul_le_mul_of_nonneg_left q1 (N0 (-(1/3))).le
    simp only [rpow_zero,one_mul] at s4
    change 865*N (-(1/6)) ≤ 1/8 at s4
    change M (-(1/4))*5184 ≤ 1/8 at s3
    change 16000000*(x^(1/6:ℝ)*N (-(1/3))) ≤ 1/8 at s5
    rw [mul_comm (x^(1/6:ℝ))] at s5
    have q3 := (mul_le_mul_of_nonneg_left q2 (by norm_num : (0:ℝ) ≤ 16000000)).trans s5
    refine (add_le_add (add_le_add r1 le_rfl) q3).trans ?_
    linarith only [s3,s4]

/-- Any deterministic price of order at most log n is far from optimal for some family of fits. -/
theorem price_fails {Z : ℕ → ℝ} {C : ℝ} (hZ : ∀ᶠ n in atTop, 0 ≤ Z n)
    (hC : ∀ᶠ n : ℕ in atTop, Z n ≤ C*log n) :
    let V := gap width
    let W := fun n => (countScale V n)⁻¹
    ∃ E, Family id V W width (fun x => 2*x) 1 E ∧
      Tendsto (scaledGap 0 (fun x => 2*x) W V E Z) atTop atTop := by
  intro V W
  let risk := fun (n : ℕ) (F : (Fin n → ℝ) → Bins) => ∫ X, powerLoss 0 (1/n) (ext ramp) X (F X) ∂iidLaw (densLaw ramp) n
  have key : ∀ᶠ n : ℕ in atTop, ∃ E : ℝ → (Fin n → ℝ) → Bins,
      (∀ p, 0 ≤ p → Coded (E p) ∧ ∀ X, NearMax (width n) 1 (criterion 1 p X) (E p X)) ∧
      ((n:ℝ)^(-(1/3):ℝ)*(gap width n)^(-(1/12):ℝ))^2/48 ≤ risk n (E (Z n)) -
        risk n (E (Z n+width n^2/8)) := by
    filter_upwards [hZ,sizes hZ hC,eventually_gt_atTop 0] with n z0 h hn
    obtain ⟨F,G,h1,h2,h3,h4,h5⟩ := h
    have hw : 0 < width n := rpow_pos_of_pos (by exact_mod_cast hn) _
    have hw1 : width n ≤ 1 := rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn) (by norm_num)
    have hq : 0 < width n^2/8 := by positivity
    refine ⟨fun p => if p = Z n then F else if p = Z n+width n^2/8 then G else
      Extreme.Fast.powerEstimator 1 width (fun _ => p) n,fun p hp => ?_,?_⟩
    · beta_reduce
      split_ifs with a b
      · exact ⟨h1,fun X => near_mono (a ▸ h3 X) (by norm_num)⟩
      · refine ⟨h2,fun X => near_mono (δ := 3/4+(p-Z n)/width n^2)
          (near_price hw (by linarith) (h4 X)) ?_⟩
        have : (p-Z n)/width n^2 = 1/8 := by rw [b]; field_simp; ring
        rw [this]; norm_num
      · exact Extreme.Fast.powerEstimator_spec zero_le_one hw hw1 hp
    · beta_reduce
      rw [ite_eq_left rfl,ite_eq_right (by linarith : Z n+width n^2/8 ≠ Z n),ite_eq_left rfl]
      exact h5
  let E := fun n : ℕ => if h : ∃ E : ℝ → (Fin n → ℝ) → Bins,
      (∀ p, 0 ≤ p → Coded (E p) ∧ ∀ X, NearMax (width n) 1 (criterion 1 p X) (E p X)) ∧
      ((n:ℝ)^(-(1/3):ℝ)*(gap width n)^(-(1/12):ℝ))^2/48 ≤ risk n (E (Z n)) -
        risk n (E (Z n+width n^2/8)) then h.choose else fun _ _ => {(0,1)}
  have hE := key.mono fun n h => by
    have h' : E n = h.choose := dite_eq_left h
    exact h' ▸ h.choose_spec
  refine ⟨E,⟨regime,zero_le_one,hE.mono fun n h p hp =>
    ⟨Extreme.Fast.EventMeas.of_coded (h.1 p hp).1 _,ae_of_all _ (h.1 p hp).2⟩⟩,?_⟩
  have hV : Tendsto V atTop atTop := Extreme.Fast.dense_half.gap_top
  refine tendsto_atTop_mono' atTop ?_
    (((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/6)).comp hV).atTop_div_const (by norm_num : (0:ℝ) < 48))
  filter_upwards [hE,hZ,eventually_gt_atTop 0,hV.eventually_gt_atTop 0] with n h z0 hn hVn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hw : 0 < width n := rpow_pos_of_pos hn' _
  have e (p : ℝ) : riskAt 0 (fun x => 2*x) W E n p = (countScale V n)^2*risk n (E n p) := by
    change ((W n)⁻¹)^2*(∫ X, powerLoss 0 (mix 0 n) _ X (E n p X) ∂_) = _
    simp only [W,inv_inv,mix,ite_true]
    rfl
  have hinf : best 0 (fun x => 2*x) W E n ≤ (countScale V n)^2*risk n (E n (Z n+width n^2/8)) := by
    refine csInf_le ⟨0,?_⟩ ⟨Z n+width n^2/8,by simp only [mem_Ici]; positivity,e _⟩
    rintro _ ⟨p,hp,rfl⟩
    rw [e]
    refine mul_nonneg (sq_nonneg _) (integral_nonneg fun X => ?_)
    have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
    exact loss_nn (by positivity) ((div_le_one hn').mpr hn1) ((h.1 p hp).2 X).valid
  have h2 : 0 ≤ (countScale V n)^2 := sq_nonneg _
  have h3 := mul_le_mul_of_nonneg_left h.2 h2
  rw [mul_sub] at h3
  have h4 : (countScale V n)^2*(((n:ℝ)^(-(1/3):ℝ)*(V n)^(-(1/12):ℝ))^2/48)*V n = V n^(1/6:ℝ)/48 := by
    have hv := hVn
    unfold countScale
    rw [div_rpow hn'.le hv.le,div_pow,mul_pow,← rpow_natCast ((n:ℝ)^_) 2,← rpow_natCast ((n:ℝ)^_) 2,
      ← rpow_natCast ((V n)^_) 2,← rpow_natCast ((V n)^_) 2,← rpow_mul hn'.le,← rpow_mul hn'.le,
      ← rpow_mul hv.le,← rpow_mul hv.le]
    have a1 : (n:ℝ)^((1/3:ℝ)*(2:ℕ))*(n:ℝ)^(-(1/3:ℝ)*(2:ℕ)) = 1 := by
      rw [← rpow_add hn']; norm_num
    have a2 : V n^(-(1/12:ℝ)*(2:ℕ))*V n = V n^(1/6:ℝ)*V n^((1/3:ℝ)*(2:ℕ)) := by
      rw [← rpow_add_one hv.ne',← rpow_add hv]; norm_num
    have a3 : 0 < V n^((1/3:ℝ)*(2:ℕ)) := by positivity
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_eq_iff a3.ne']
    linear_combination (V n^(-(1/12:ℝ)*(2:ℕ))*V n/48)*a1+a2/48
  change V n^(1/6:ℝ)/48 ≤ V n*(riskAt 0 (fun x => 2*x) W E n (Z n)-best 0 (fun x => 2*x) W E n)
  rw [← h4,e,mul_comm (V n)]
  exact mul_le_mul_of_nonneg_right (h3.trans (by linarith)) hVn.le

/-- **The stated price fails for 2x.** For positive densities the best price is
L + (11/3) log L + s for a constant s (`SlopeSumOptimal.sharp`). For the density 2x, least width
n^(-1/2), least squares fits and twice the Kullback–Leibler loss, with heights mixed with the uniform density of
weight 1/n, no constant s will do: some family of fits within one unit loses more than any multiple of 1/L. -/
theorem stated_price_fails (s : ℝ) :
    let V := gap width
    let W := fun n => (countScale V n)⁻¹
    ∃ E, Family id V W width (fun x => 2*x) 1 E ∧
      Tendsto (scaledGap 0 (fun x => 2*x) W V E (prices V s)) atTop atTop := by
  have hV : Tendsto (gap width) atTop atTop := Extreme.Fast.dense_half.gap_top
  refine price_fails (C := 2+|s|) (prices_nn hV s) ?_
  filter_upwards [eventually_gt_atTop 0,
    (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 3] with n hn hl
  change 3 ≤ log (n:ℝ) at hl
  unfold prices Extreme.Fast.EndpointPrice.price
  rw [gap_width hn]
  have h1 := log_le_sub_one_of_pos (show 0 < log (n:ℝ)/3 by linarith)
  have h2 := le_abs_self s
  have h3 : |s| ≤ |s| * log n := le_mul_of_one_le_right (abs_nonneg s) (by linarith)
  linarith

end OracleCount.NearZero
