module

public import Budget.LimitFacts
import Mathlib.Tactic

/-! # The gain of a price in terms of Q

Near x the gain P(t/f) - P(0) of order (t/f)^(5/6) gives t^(5/6) |f'|^(2/3) f^(-1/6). So the
integral Q appears. Also Lemma 7: the maximum of A t^(5/6) - l t. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.Budget
open GeneralPilot SharpRisk

variable {f : ℝ → ℝ} {t l c K A : ℝ}

/-! ### Lemma 7 -/

/-- The scalar inequality behind Lemma 7, with t = u^6. -/
theorem five_six {a u : ℝ} (ha : 0 ≤ a) (hu : 0 ≤ u) : 6*a*u^5 ≤ 5*u^6 + a^6 := by
  have h : 5*u^6 + a^6 - 6*a*u^5 = (u-a)^2*(5*u^4 + 4*u^3*a + 3*u^2*a^2 + 2*u*a^3 + a^4) := by ring
  have : 0 ≤ (u-a)^2*(5*u^4 + 4*u^3*a + 3*u^2*a^2 + 2*u*a^3 + a^4) := by positivity
  linarith

theorem pow_five_six {u : ℝ} (hu : 0 ≤ u) : (u^6)^(5/6:ℝ) = u^5 := by
  rw [← Real.rpow_natCast u 6, ← Real.rpow_mul hu, ← Real.rpow_natCast u 5]; norm_num

/-- **Lemma 7**, the upper bound. -/
theorem sup_five_six (hA : 0 ≤ A) (hl : 0 < l) (ht : 0 ≤ t) :
    A*t^(5/6:ℝ) - l*t ≤ 5^5*A^6/(6^6*l^5) := by
  set u := t^(1/6:ℝ)
  have hu : 0 ≤ u := by positivity
  have h6 : u^6 = t := by rw [← Real.rpow_natCast, ← Real.rpow_mul ht]; norm_num
  have h1 := five_six (show 0 ≤ 5*A/(6*l) by positivity) hu
  rw [← h6, pow_five_six hu]
  have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ l/5 by positivity)
  have e1 : l/5*(6*(5*A/(6*l))*u^5) = A*u^5 := by field_simp
  have e2 : l/5*(5*u^6 + (5*A/(6*l))^6) = l*u^6 + 5^5*A^6/(6^6*l^5) := by field_simp
  linarith

/-- **Lemma 7**, the point of the maximum. -/
theorem max_five_six (hA : 0 ≤ A) (hl : 0 < l) :
    A*((5*A/(6*l))^6)^(5/6:ℝ) - l*(5*A/(6*l))^6 = 5^5*A^6/(6^6*l^5) := by
  rw [pow_five_six (by positivity)]; field_simp; ring

/-! ### The density of Q -/

/-- The integrand of Q. It is 0 where f = 0, since 0^(-1/6) = 0 in Lean. -/
def qDens (f : ℝ → ℝ) (x : ℝ) : ℝ := |deriv f x|^(2/3:ℝ) * f x^(-(1/6):ℝ)

theorem qDens_nonneg {x : ℝ} (hx : 0 ≤ f x) : 0 ≤ qDens f x := by unfold qDens; positivity

theorem budgetQ_eq (h : H1Density f) :
    budgetQ f = ∫⁻ x in Ioc (0:ℝ) 1, ENNReal.ofReal (qDens f x) := by
  rw [budgetQ, ← restrict_Ioc_eq_restrict_Icc]
  refine setLIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
  split_ifs with h0
  · rfl
  · have h1 : f x = 0 := le_antisymm (not_lt.mp h0) (h.nonneg x (Ioc_subset_Icc_self hx))
    rw [qDens, h1, Real.zero_rpow (by norm_num), mul_zero, ENNReal.ofReal_zero]

theorem dens_ae (h : H1Density f) : AEMeasurable f (volume.restrict (Ioc 0 1)) :=
  h.dens.cont.measurable.aemeasurable.congr
    ((ae_restrict_mem measurableSet_Ioc).mono fun _ hx => ext_eq (Ioc_subset_Icc_self hx))

theorem qDens_ae (h : H1Density f) :
    AEMeasurable (fun x => ENNReal.ofReal (qDens f x)) (volume.restrict (Ioc 0 1)) :=
  (((continuous_abs.measurable.comp (measurable_deriv f)).aemeasurable.pow_const _).mul
    ((dens_ae h).pow_const _)).ennreal_ofReal

/-- The weight at x times (t/f)^(5/6). -/
theorem weight_eq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (ht : 0 ≤ t) :
    (b*a)^(2/3:ℝ) * (t/b)^(5/6:ℝ) = t^(5/6:ℝ) * (a^(2/3:ℝ) * b^(-(1/6):ℝ)) := by
  rw [Real.mul_rpow hb.le ha, Real.div_rpow ht hb.le, show (-(1/6):ℝ) = 2/3 - 5/6 by norm_num,
    Real.rpow_sub hb]
  ring

/-! ### The gain as an integral in [0,∞] -/

/-- The gain at x. -/
def gainD (f : ℝ → ℝ) (t x : ℝ) : ℝ :=
  (f x * |deriv f x|)^(2/3:ℝ) * (priceP (t / f x) - SharpRisk.sharpC)

theorem gainD_nonneg (ht : 0 ≤ t) {x : ℝ} (hx : 0 ≤ f x) : 0 ≤ gainD f t x := by
  have h1 : (0:ℝ) ≤ t / f x := div_nonneg ht hx
  have h2 := priceP_mono (mem_Ici.2 le_rfl) h1 h1
  rw [priceP_zero] at h2
  exact mul_nonneg (by positivity) (sub_nonneg.2 h2)

theorem gain_lintegral (h : H1Density f) (ht : 0 ≤ t) :
    ENNReal.ofReal (priceG f t - priceG f 0) =
      ∫⁻ x in Ioc (0:ℝ) 1, ENNReal.ofReal (gainD f t x) := by
  have hi : IntervalIntegrable (gainD f t) volume 0 1 := by
    refine ((price_integrable h ht).sub (price_integrable h le_rfl)).congr fun x _ => ?_
    simp only [gainD, zero_div, priceP_zero, mul_sub]
  rw [priceG_gain h ht, intervalIntegral.integral_of_le zero_le_one]
  exact ofReal_integral_eq_lintegral_ofReal hi.1
    ((ae_restrict_mem measurableSet_Ioc).mono fun x hx =>
      gainD_nonneg ht (h.nonneg x (Ioc_subset_Icc_self hx)))

/-- **The upper bound for the gain.** -/
theorem gain_le (hP : ∀ s : ℝ, 0 < s → priceP s - SharpRisk.sharpC ≤ K * s^(5/6:ℝ)) (hK : 0 ≤ K)
    (h : H1Density f) (hQ : budgetQ f ≠ ⊤) (ht : 0 ≤ t) :
    priceG f t - priceG f 0 ≤ K * (budgetQ f).toReal * t^(5/6:ℝ) := by
  rcases ht.eq_or_lt with rfl | ht0
  · rw [sub_self]; positivity
  have h1 : ENNReal.ofReal (priceG f t - priceG f 0) ≤
      ENNReal.ofReal (K * t^(5/6:ℝ)) * budgetQ f := by
    rw [gain_lintegral h ht, budgetQ_eq h, ← lintegral_const_mul'' _ (qDens_ae h)]
    refine setLIntegral_mono' measurableSet_Ioc fun x hx => ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have ha := abs_nonneg (deriv f x)
    rcases (h.nonneg x (Ioc_subset_Icc_self hx)).eq_or_lt with h0 | h0
    · rw [gainD, qDens, ← h0, zero_mul, Real.zero_rpow (by norm_num), zero_mul,
        Real.zero_rpow (by norm_num), mul_zero, mul_zero]
    · refine (mul_le_mul_of_nonneg_left (hP _ (div_pos ht0 h0)) (by positivity)).trans_eq ?_
      rw [mul_left_comm, weight_eq ha h0 ht, qDens]; ring
  rw [← ENNReal.ofReal_toReal hQ, ← ENNReal.ofReal_mul (by positivity)] at h1
  have h2 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h1
  linarith

/-- **The lower bound for the gain.** Any number M below Q can be reached for small prices. -/
theorem gain_ge (hc : 0 ≤ c)
    (hP : ∀ s : ℝ, 0 < s → s ≤ 1 → c * s^(5/6:ℝ) ≤ priceP s - SharpRisk.sharpC)
    (h : H1Density f) {M : ℝ} (hMQ : ENNReal.ofReal M < budgetQ f) :
    ∃ t₁ : ℝ, 0 < t₁ ∧ ∀ t, 0 < t → t ≤ t₁ →
      c * M * t^(5/6:ℝ) ≤ priceG f t - priceG f 0 := by
  -- the part of Q where f is at least 1/(k+1)
  let q (k : ℕ) (x : ℝ) : ℝ≥0∞ :=
    {x | 1/((k:ℝ)+1) ≤ ext f x}.indicator (fun x => ENNReal.ofReal (qDens f x)) x
  have hS (k : ℕ) : MeasurableSet {x | 1/((k:ℝ)+1) ≤ ext f x} :=
    measurableSet_le measurable_const h.dens.cont.measurable
  have hmono (x : ℝ) : Monotone fun k => q k x := by
    intro i j hij
    refine indicator_le_indicator_of_subset (fun y hy => ?_) (fun _ => bot_le) x
    have h1 : (i:ℝ) ≤ j := by exact_mod_cast hij
    have h2 : 1/((i:ℝ)+1) ≤ ext f y := hy
    exact (one_div_le_one_div_of_le (by positivity) (by linarith)).trans h2
  have hsup : budgetQ f = ⨆ k, ∫⁻ x in Ioc (0:ℝ) 1, q k x := by
    rw [budgetQ_eq h, ← lintegral_iSup' (fun k => (qDens_ae h).indicator (hS k))
      (ae_of_all _ hmono)]
    refine setLIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
    have hx' := Ioc_subset_Icc_self hx
    refine le_antisymm ?_ (iSup_le fun k => indicator_le_self _ _ x)
    rcases (h.nonneg x hx').eq_or_lt with h0 | h0
    · rw [qDens, ← h0, Real.zero_rpow (by norm_num), mul_zero, ENNReal.ofReal_zero]
      exact bot_le
    · obtain ⟨k, hk⟩ := exists_nat_one_div_lt h0
      have hm : x ∈ {x | 1/((k:ℝ)+1) ≤ ext f x} := by
        rw [mem_ofPred_eq, ext_eq hx']; exact hk.le
      exact le_iSup_of_le k
        (indicator_of_mem hm (fun x => ENNReal.ofReal (qDens f x))).ge
  rw [hsup] at hMQ
  obtain ⟨k, hk⟩ := lt_iSup_iff.mp hMQ
  refine ⟨1/((k:ℝ)+1), by positivity, fun t ht htk => ?_⟩
  have h1 : ENNReal.ofReal (c * t^(5/6:ℝ)) * ENNReal.ofReal M ≤
      ENNReal.ofReal (priceG f t - priceG f 0) := by
    refine (mul_le_mul_right hk.le _).trans ?_
    rw [gain_lintegral h ht.le, ← lintegral_const_mul'' _ ((qDens_ae h).indicator (hS k))]
    refine setLIntegral_mono' measurableSet_Ioc fun x hx => ?_
    have hx' := Ioc_subset_Icc_self hx
    by_cases h0 : x ∈ {x | 1/((k:ℝ)+1) ≤ ext f x}
    · simp only [indicator_of_mem h0]
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [mem_ofPred_eq, ext_eq hx'] at h0
      have hf : 0 < f x := lt_of_lt_of_le (by positivity) h0
      have h2 := hP (t / f x) (div_pos ht hf) ((div_le_one hf).mpr (htk.trans h0))
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h2
        (by positivity : 0 ≤ (f x * |deriv f x|)^(2/3:ℝ)))
      rw [mul_left_comm, weight_eq (abs_nonneg _) hf ht.le, qDens]; ring
    · simp only [indicator_of_notMem h0, mul_zero, zero_le]
  rw [← ENNReal.ofReal_mul (by positivity)] at h1
  have h3 : 0 ≤ priceG f t - priceG f 0 :=
    sub_nonneg.2 (priceG_mono h (mem_Ici.2 le_rfl) ht.le ht.le)
  have h2 := (ENNReal.ofReal_le_ofReal_iff h3).mp h1
  linarith

end OracleCount.Budget
