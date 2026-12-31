import CountCurve.Tail
import Mathlib.Tactic

/-! # The largest height of a histogram with bins of width at least w

One integrable variable bounds the heights of all these histograms. Its mean is at most a constant
plus a multiple of log(1/w) / (n w). -/

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace OracleCount.HoldOut
open BinNumber FrequencyRule SharpRisk GeneralPilot CountCurve

variable {f : ℝ → ℝ} {n k : ℕ} {F w l r : ℝ}

/-- A histogram as a step function. -/
theorem hist_step {c : Fin (k+1) → ℝ} (hc : BinNumber.Cuts c) (X : Fin n → ℝ) (x : ℝ) :
    histogram X (cutBins c) x = stepFn c (fun i => sampleHeight X (c i.castSucc) (c i.succ)) x :=
  hc.sum fun e => (Ico e.1 e.2).indicator (fun _ => sampleHeight X e.1 e.2) x

theorem mass_mono {l' r' : ℝ} (X : Fin n → ℝ) (hl : l' ≤ l) (hr : r ≤ r') :
    sampleMass X l r ≤ sampleMass X l' r' := by
  unfold sampleMass
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => ?_) (Nat.cast_nonneg _)
  by_cases h : l ≤ X i ∧ X i < r
  · rw [ite_eq_left h, ite_eq_left ⟨hl.trans h.1, h.2.trans_le hr⟩]
  · rw [ite_eq_right h]; split_ifs <;> norm_num

theorem law_Ico (h : H1Density f) (hF : ∀ x, ext f x ≤ F) (hw : 0 ≤ w) (l : ℝ) :
    ∫ x, (Ico l (l+w)).indicator (fun _ => (1:ℝ)) x ∂densLaw f ≤ F*w := by
  have hF0 : 0 ≤ F := (h.dens.nonneg 0).trans (hF 0)
  rw [← h.law_ext, law_integral h.dens, intervalIntegral.integral_of_le zero_le_one]
  have i1 : IntegrableOn (fun x => (Ico l (l+w)).indicator (fun _ => (1:ℝ)) x) (Ioc 0 1) :=
    (integrable_const (1:ℝ)).indicator measurableSet_Ico
  have hle : ∀ x, (Ico l (l+w)).indicator (fun _ => (1:ℝ)) x*ext f x ≤
      F*(Ico l (l+w)).indicator (fun _ => (1:ℝ)) x := fun x => by
    by_cases hx : x ∈ Ico l (l+w)
    · simp only [indicator_of_mem hx]; linarith [hF x]
    · simp only [indicator_of_notMem hx]; simp
  have h1 : ∫ x in Ioc (0:ℝ) 1, (Ico l (l+w)).indicator (fun _ => (1:ℝ)) x*ext f x ≤
      ∫ x in Ioc (0:ℝ) 1, F*(Ico l (l+w)).indicator (fun _ => (1:ℝ)) x := by
    refine integral_mono_of_nonneg (ae_of_all _ fun x => ?_) (i1.const_mul F) (ae_of_all _ hle)
    exact mul_nonneg (indicator_nonneg (fun _ _ => zero_le_one) _) (h.dens.nonneg x)
  refine h1.trans ?_
  rw [integral_const_mul, integral_indicator_const (1:ℝ) measurableSet_Ico, smul_eq_mul, mul_one]
  refine mul_le_mul_of_nonneg_left ?_ hF0
  refine (ENNReal.toReal_mono (by simp) (Measure.restrict_apply_le _ _)).trans_eq ?_
  rw [Real.volume_Ico, ENNReal.toReal_ofReal (by linarith)]; ring

/-- The exponential moment of the number of observations in a cell. -/
theorem cell_exp (h : H1Density f) (hF : ∀ x, ext f x ≤ F) (hw : 0 ≤ w) (hn : 0 < n) (l : ℝ) :
    Integrable (fun X : Fin n → ℝ => Real.exp (n*sampleMass X l (l+w))) (sampleLaw f n) ∧
    ∫ X, Real.exp (n*sampleMass X l (l+w)) ∂sampleLaw f n ≤ Real.exp (2*F*w*n) := by
  have hn' : (n:ℝ) ≠ 0 := by positivity
  have := h.prob
  let u := fun x => Real.exp ((Ico l (l+w)).indicator (fun _ => (1:ℝ)) x)
  have e1 : ∀ X : Fin n → ℝ, Real.exp (n*sampleMass X l (l+w)) = ∏ i, u (X i) := fun X => by
    rw [sampleMass, mul_div_cancel₀ _ hn', Real.exp_sum]
    exact Finset.prod_congr rfl fun i _ => by simp [u, indicator, mem_Ico]
  have hm : Measurable u := Real.measurable_exp.comp (measurable_const.indicator measurableSet_Ico)
  have hu : ∀ x, u x ≤ 1 + 2*(Ico l (l+w)).indicator (fun _ => (1:ℝ)) x := fun x => by
    simp only [u]
    by_cases hx : x ∈ Ico l (l+w)
    · simp only [indicator_of_mem hx]; linarith [Real.exp_one_lt_d9]
    · simp only [indicator_of_notMem hx]; simp
  have i2 : Integrable (fun x => (Ico l (l+w)).indicator (fun _ => (1:ℝ)) x) (densLaw f) :=
    (integrable_const (1:ℝ)).indicator measurableSet_Ico
  have i3 : Integrable (fun x => 1 + 2*(Ico l (l+w)).indicator (fun _ => (1:ℝ)) x) (densLaw f) :=
    (integrable_const _).add (i2.const_mul 2)
  have iu : Integrable u (densLaw f) := i3.mono' hm.aestronglyMeasurable (ae_of_all _ fun x => by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact hu x)
  have h1 : ∫ x, u x ∂densLaw f ≤ Real.exp (2*F*w) := by
    refine (integral_mono iu i3 hu).trans ?_
    rw [integral_add (integrable_const _) (i2.const_mul 2), integral_const_mul]
    simp only [integral_const, probReal_univ, one_smul]
    linarith [law_Ico h hF hw l, Real.add_one_le_exp (2*F*w)]
  simp only [e1]
  refine ⟨Integrable.fintype_prod (ι := Fin n) (E := ℝ) (μ := fun _ => densLaw f) (f := fun _ => u) fun _ => iu, ?_⟩
  change ∫ X : Fin n → ℝ, ∏ i, u (X i) ∂(Measure.pi fun _ => densLaw f) ≤ _
  rw [integral_fintype_prod_eq_pow u, Fintype.card_fin]
  calc _ ≤ (Real.exp (2*F*w))^n := pow_le_pow_left₀ (integral_nonneg fun _ => (Real.exp_pos _).le) h1 n
    _ = _ := by rw [← Real.exp_natCast_mul]; ring_nf

/-- **One bound for all heights.** -/
theorem heights (h : H1Density f) (hF : ∀ x, ext f x ≤ F) (hn : 0 < n) (hw : 0 < w) :
    ∃ H : (Fin n → ℝ) → ℝ, Measurable H ∧ (∀ X, 0 ≤ H X) ∧ Integrable H (sampleLaw f n) ∧
      ∫ X, H X ∂sampleLaw f n ≤ 6*F + 3*(Real.log (1/w+1) + 1)/(n*w) ∧
      ∀ X k (c : Fin (k+1) → ℝ), WideCuts w c → ∀ x, |histogram X (cutBins c) x| ≤ H X := by
  have := sampleLaw_prob h n
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hF0 : 0 ≤ F := (h.dens.nonneg 0).trans (hF 0)
  let J := ⌊1/w⌋₊ + 1
  have hJ : (J:ℝ) ≤ 1/w + 1 := by
    simp only [J]; push_cast; linarith [Nat.floor_le (show 0 ≤ 1/w by positivity)]
  have hJ1 : (1:ℝ) ≤ J := by exact_mod_cast Nat.succ_pos _
  set A : ℝ := J*Real.exp (2*F*w*n) with hA
  have hA0 : 0 < A := by positivity
  have hAl : Real.log A = Real.log J + 2*F*w*n := by
    rw [hA, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
  have hAl0 : 0 ≤ Real.log A := by rw [hAl]; have := Real.log_nonneg hJ1; positivity
  let E := fun (j : ℕ) (X : Fin n → ℝ) => Real.exp (n*sampleMass X (j*w) (j*w+w))
  have hE := fun j : ℕ => cell_exp h hF hw.le hn (j*w)
  let S := fun X : Fin n → ℝ => ∑ j ∈ Finset.range J, E j X
  have iS : Integrable S (sampleLaw f n) := integrable_finsetSum _ fun j _ => (hE j).1
  have mS : Measurable S := Finset.measurable_sum _ fun j _ =>
    Real.measurable_exp.comp ((measurable_sampleMass n _ _).const_mul _)
  have S0 : ∀ X, 0 ≤ S X := fun X => Finset.sum_nonneg fun j _ => (Real.exp_pos _).le
  let M := fun X => Real.log A + S X/A
  have M0 : ∀ X, 0 ≤ M X := fun X => add_nonneg hAl0 (div_nonneg (S0 X) hA0.le)
  have iM : Integrable M (sampleLaw f n) := (integrable_const _).add (iS.div_const _)
  have hcell : ∀ X, ∀ j < J, n*sampleMass X (j*w) (j*w+w) ≤ M X := fun X j hj => by
    have h1 : E j X ≤ S X := Finset.single_le_sum (f := fun j => E j X)
      (fun j _ => (Real.exp_pos _).le) (Finset.mem_range.mpr hj)
    have h2 := Real.add_one_le_exp (n*sampleMass X (j*w) (j*w+w) - Real.log A)
    rw [Real.exp_sub, Real.exp_log hA0] at h2
    have h3 : E j X/A ≤ S X/A := by gcongr
    change _ ≤ E j X/A at h2
    simp only [M]; linarith
  have hrun : ∀ X (j m : ℕ), j + m ≤ J → n*sampleMass X (j*w) ((j+m)*w) ≤ m*M X := fun X j m => by
    induction m with
    | zero => intro _; rw [Nat.cast_zero, add_zero, sampleMass_eq X le_rfl, sub_self]; simp
    | succ m ih =>
      intro hm
      have h1 := ih (by omega)
      have h2 := hcell X (j+m) (by omega)
      have h3 := sampleMass_split X (l := j*w) (x := (j+m)*w) (r := (j+m)*w+w) (by nlinarith [(Nat.cast_nonneg m : (0:ℝ) ≤ m)]) (by linarith)
      push_cast at h2 ⊢
      rw [show ((j:ℝ)+(m+1))*w = (j+m)*w+w by ring, ← h3]
      linarith
  refine ⟨fun X => 3*M X/(n*w), ((mS.div_const _).const_add _).const_mul 3 |>.div_const _,
    fun X => by have := M0 X; positivity, (iM.const_mul 3).div_const _, ?_, fun X k c hc x => ?_⟩
  · rw [integral_div, integral_const_mul, integral_add (integrable_const _) (iS.div_const _), integral_div,
      integral_finsetSum _ fun j _ => (hE j).1]
    simp only [integral_const, probReal_univ, one_smul]
    have h1 : ∑ j ∈ Finset.range J, ∫ X, E j X ∂sampleLaw f n ≤ A := by
      refine (Finset.sum_le_sum fun j _ => (hE j).2).trans ?_
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have h2 : (∑ j ∈ Finset.range J, ∫ X, E j X ∂sampleLaw f n)/A ≤ 1 := by rw [div_le_one hA0]; exact h1
    have h3 : Real.log J ≤ Real.log (1/w+1) := Real.log_le_log (by linarith) hJ
    have e : 6*F + 3*(Real.log (1/w+1) + 1)/(n*w) = 3*(Real.log (1/w+1) + 2*F*w*n + 1)/(n*w) := by
      field_simp; ring
    rw [e]
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by norm_num)) (by positivity)
    change Real.log A + (∑ j ∈ Finset.range J, ∫ X, E j X ∂sampleLaw f n)/A ≤ _
    linarith
  · have hC := hc.cuts hw
    have hH : 0 ≤ 3*M X/(n*w) := by have := M0 X; positivity
    rw [hist_step hC]
    refine stepFn_bound hC hH (fun i => ?_) x
    have hwi := hc.wide i
    have hl := (hC.mem i.castSucc).1
    have hr := (hC.mem i.succ).2
    set a := c i.castSucc
    set r := c i.succ
    let j := ⌊a/w⌋₊
    let t := ⌈r/w⌉₊
    have j1 : (j:ℝ)*w ≤ a := by
      rw [← le_div_iff₀ hw]; exact Nat.floor_le (by positivity)
    have j2 : a < (j+1)*w := by rw [← div_lt_iff₀ hw]; exact Nat.lt_floor_add_one _
    have t1 : r ≤ t*w := by rw [← div_le_iff₀ hw]; exact Nat.le_ceil _
    have t2 : (t:ℝ)*w < r + w := by
      have := Nat.ceil_lt_add_one (show 0 ≤ r/w by apply div_nonneg <;> linarith)
      have h1 := mul_lt_mul_of_pos_right this hw
      rwa [add_mul, div_mul_cancel₀ _ hw.ne', one_mul] at h1
    have jt : j ≤ t := by
      have : (j:ℝ)*w ≤ t*w := by linarith
      exact_mod_cast le_of_mul_le_mul_right this hw
    have tJ : t ≤ J := by
      refine (Nat.ceil_mono (show r/w ≤ 1/w by gcongr)).trans (Nat.ceil_le_floor_add_one _)
    have h1 := hrun X j (t-j) (by omega)
    rw [Nat.cast_sub jt, show (j:ℝ) + (t-j) = t by ring] at h1
    have h2 := mass_mono X j1 t1
    have h3 : ((t:ℝ)-j)*w ≤ 3*(r-a) := by linarith
    have hs : 0 ≤ sampleMass X a r := by rw [sampleMass_card]; positivity
    have hd : 0 < r - a := by linarith
    rw [sampleHeight, abs_of_nonneg (div_nonneg hs hd.le), div_le_div_iff₀ hd (by positivity)]
    calc sampleMass X a r*(n*w) ≤ (n*sampleMass X (j*w) (t*w))*w := by nlinarith [mul_le_mul_of_nonneg_left h2 (mul_pos hn' hw).le]
      _ ≤ ((t-j)*M X)*w := by gcongr
      _ = ((t-j)*w)*M X := by ring
      _ ≤ 3*(r-a)*M X := mul_le_mul_of_nonneg_right h3 (M0 X)
      _ = _ := by ring

end OracleCount.HoldOut
