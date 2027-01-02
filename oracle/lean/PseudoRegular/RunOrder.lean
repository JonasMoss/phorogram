module

public import PseudoRegular.RunDual
public import Budget.OrderMain
public import Budget.SmallOrder
import Mathlib.Tactic

/-! # From run prices to large budgets, following Budget.OrderGain and Budget.OrderMain -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular
open GeneralPilot SharpRisk Budget

variable {f : ℝ → ℝ} {l c K : ℝ}

def extraD (f : ℝ → ℝ) (t x : ℝ) : ℝ :=
  (f x * |deriv f x|)^(2/3:ℝ) * (priceU (t / f x) - SharpRisk.sharpC)

theorem extraD_nonneg (ht : 0 ≤ t) {x : ℝ} (hx : 0 ≤ f x) : 0 ≤ extraD f t x := by
  have h1 : (0:ℝ) ≤ t / f x := div_nonneg ht hx
  have h2 := priceU_mono (mem_Ici.2 le_rfl) h1 h1
  rw [priceU_zero] at h2
  exact mul_nonneg (by positivity) (sub_nonneg.2 h2)

theorem extra_lintegral (h : H1Density f) (ht : 0 ≤ t) :
    ENNReal.ofReal (runG f t - runG f 0) =
      ∫⁻ x in Ioc (0:ℝ) 1, ENNReal.ofReal (extraD f t x) := by
  have hi : IntervalIntegrable (extraD f t) volume 0 1 := by
    refine ((run_integrable h ht).sub (run_integrable h le_rfl)).congr fun x _ => ?_
    simp only [extraD, zero_div, priceU_zero, mul_sub]
  rw [runG_gain h ht, intervalIntegral.integral_of_le zero_le_one]
  exact ofReal_integral_eq_lintegral_ofReal hi.1
    ((ae_restrict_mem measurableSet_Ioc).mono fun x hx =>
      extraD_nonneg ht (h.nonneg x (Ioc_subset_Icc_self hx)))

/-- **The upper bound for the gain.** -/
theorem extra_le (hP : ∀ s : ℝ, 0 < s → priceU s - SharpRisk.sharpC ≤ K * s^(5/6:ℝ)) (hK : 0 ≤ K)
    (h : H1Density f) (hQ : budgetQ f ≠ ⊤) (ht : 0 ≤ t) :
    runG f t - runG f 0 ≤ K * (budgetQ f).toReal * t^(5/6:ℝ) := by
  rcases ht.eq_or_lt with rfl | ht0
  · rw [sub_self]; positivity
  have h1 : ENNReal.ofReal (runG f t - runG f 0) ≤
      ENNReal.ofReal (K * t^(5/6:ℝ)) * budgetQ f := by
    rw [extra_lintegral h ht, budgetQ_eq h, ← lintegral_const_mul'' _ (qDens_ae h)]
    refine setLIntegral_mono' measurableSet_Ioc fun x hx => ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have ha := abs_nonneg (deriv f x)
    rcases (h.nonneg x (Ioc_subset_Icc_self hx)).eq_or_lt with h0 | h0
    · rw [extraD, qDens, ← h0, zero_mul, Real.zero_rpow (by norm_num), zero_mul,
        Real.zero_rpow (by norm_num), mul_zero, mul_zero]
    · refine (mul_le_mul_of_nonneg_left (hP _ (div_pos ht0 h0)) (by positivity)).trans_eq ?_
      rw [mul_left_comm, weight_eq ha h0 ht, qDens]; ring
  rw [← ENNReal.ofReal_toReal hQ, ← ENNReal.ofReal_mul (by positivity)] at h1
  have h2 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h1
  linarith

/-- **The lower bound for the gain.** Any number M below Q can be reached for small prices. -/
theorem extra_ge (hc : 0 ≤ c)
    (hP : ∀ s : ℝ, 0 < s → s ≤ 1 → c * s^(5/6:ℝ) ≤ priceU s - SharpRisk.sharpC)
    (h : H1Density f) {M : ℝ} (hMQ : ENNReal.ofReal M < budgetQ f) :
    ∃ t₁ : ℝ, 0 < t₁ ∧ ∀ t, 0 < t → t ≤ t₁ →
      c * M * t^(5/6:ℝ) ≤ runG f t - runG f 0 := by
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
      ENNReal.ofReal (runG f t - runG f 0) := by
    refine (mul_le_mul_right hk.le _).trans ?_
    rw [extra_lintegral h ht.le, ← lintegral_const_mul'' _ ((qDens_ae h).indicator (hS k))]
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
  have h3 : 0 ≤ runG f t - runG f 0 :=
    sub_nonneg.2 (runG_mono h (mem_Ici.2 le_rfl) ht.le ht.le)
  have h2 := (ENNReal.ofReal_le_ofReal_iff h3).mp h1
  linarith

/-- The upper bound for one density. -/
theorem cap_gain_le (hP : ∀ s : ℝ, 0 < s → priceU s - SharpRisk.sharpC ≤ K * s^(5/6:ℝ))
    (hK : 0 ≤ K) (h : H1Density f) (hQ : budgetQ f ≠ ⊤) (hl : 0 < l) :
    capG f l - SharpRisk.sharpC * (∫ x in (0:ℝ)..1, (f x * |deriv f x|)^(2/3:ℝ)) ≤
      5^5*K^6/6^6 * (budgetQ f).toReal^6 / l^5 := by
  have hq : 0 ≤ (budgetQ f).toReal := ENNReal.toReal_nonneg
  refine capG_gain_le fun t ht => ?_
  have h1 := extra_le hP hK h hQ ht
  have h2 := sup_five_six (mul_nonneg hK hq) hl ht
  have h3 : 5^5*(K*(budgetQ f).toReal)^6/(6^6*l^5) =
      5^5*K^6/6^6 * (budgetQ f).toReal^6 / l^5 := by field_simp
  linarith

/-- The lower bound for one density, with a number M below Q. -/
theorem cap_gain_ge (hc : 0 ≤ c)
    (hP : ∀ s : ℝ, 0 < s → s ≤ 1 → c * s^(5/6:ℝ) ≤ priceU s - SharpRisk.sharpC)
    (h : H1Density f) {M : ℝ} (hM : 0 ≤ M) (hMQ : ENNReal.ofReal M < budgetQ f) :
    ∀ᶠ l : ℝ in atTop, 5^5*(c*M)^6/(6^6*l^5) ≤
      capG f l - SharpRisk.sharpC * ∫ x in (0:ℝ)..1, (f x * |deriv f x|)^(2/3:ℝ) := by
  obtain ⟨t₁, ht₁, hg⟩ := extra_ge hc hP h hMQ
  have hA : 0 ≤ c*M := mul_nonneg hc hM
  have hlim : Tendsto (fun l : ℝ => (5*(c*M)/6/l)^6) atTop (𝓝 0) := by
    have h1 := (tendsto_const_nhds (x := 5*(c*M)/6)).div_atTop tendsto_id (l := atTop) (α := ℝ)
    simpa using h1.pow 6
  filter_upwards [hlim.eventually_le_const ht₁, eventually_gt_atTop 0] with l h1 hl
  rw [div_div] at h1
  have ht : 0 ≤ (5*(c*M)/(6*l))^6 := by positivity
  refine le_trans ?_ (capG_gain_ge h hl ht)
  rw [← max_five_six hA hl]
  rcases ht.eq_or_lt with h2 | h2
  · rw [← h2, Real.zero_rpow (by norm_num)]; simp
  · linarith [hg _ h2 h1]

/-- **(4) The price of limited runs has order l^{-5}**, if U(s) - U(0) has order s^(5/6). The constants
do not depend on f. -/
theorem cap_order_of
    (hP : ∃ c K : ℝ, 0 < c ∧ (∀ s : ℝ, 0 < s → s ≤ 1 →
        c * s^(5/6:ℝ) ≤ priceU s - SharpRisk.sharpC) ∧
      ∀ s : ℝ, 0 < s → priceU s - SharpRisk.sharpC ≤ K * s^(5/6:ℝ)) :
    ∃ c K : ℝ, 0 < c ∧ ∀ f : ℝ → ℝ, H1Density f →
    (∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) → budgetQ f ≠ ⊤ →
      (∀ᶠ l : ℝ in atTop, c * (budgetQ f).toReal^6 / l^5 ≤
        capG f l - SharpRisk.sharpC * ∫ x in (0:ℝ)..1, (f x * |deriv f x|)^(2/3:ℝ)) ∧
      ∀ l : ℝ, 0 < l → capG f l - SharpRisk.sharpC *
        ∫ x in (0:ℝ)..1, (f x * |deriv f x|)^(2/3:ℝ) ≤ K * (budgetQ f).toReal^6 / l^5 := by
  obtain ⟨c, K, hc, h1, h2⟩ := hP
  have hK : 0 ≤ K := by
    have h3 := (h1 1 one_pos le_rfl).trans (h2 1 one_pos)
    rw [Real.one_rpow, mul_one, mul_one] at h3
    linarith
  refine ⟨5^5*(c/2)^6/6^6, 5^5*K^6/6^6, by positivity, fun f h _ hQ => ⟨?_, fun l hl =>
    cap_gain_le h2 hK h hQ hl⟩⟩
  rcases eq_or_ne (budgetQ f) 0 with h0 | h0
  · filter_upwards [eventually_gt_atTop 0] with l hl
    rw [h0, ENNReal.toReal_zero, zero_pow (by norm_num), mul_zero, zero_div, ← runG_free]
    exact sub_nonneg.2 (capG_ge_zero h hl)
  · have hq : 0 < (budgetQ f).toReal := ENNReal.toReal_pos h0 hQ
    have h3 : ENNReal.ofReal ((budgetQ f).toReal/2) < budgetQ f := by
      refine (ENNReal.ofReal_lt_iff_lt_toReal (half_pos hq).le hQ).mpr (half_lt_self hq)
    filter_upwards [cap_gain_ge hc.le h1 h (half_pos hq).le h3, eventually_gt_atTop 0]
      with l h4 hl
    refine le_of_eq_of_le ?_ h4
    field_simp

/-- **(4) If Q is infinite**, the price of limited runs falls more slowly than l^{-5}. -/
theorem cap_slow_of
    (hP : ∃ c K : ℝ, 0 < c ∧ (∀ s : ℝ, 0 < s → s ≤ 1 →
        c * s^(5/6:ℝ) ≤ priceU s - SharpRisk.sharpC) ∧
      ∀ s : ℝ, 0 < s → priceU s - SharpRisk.sharpC ≤ K * s^(5/6:ℝ))
    (h : H1Density f) (hQ : budgetQ f = ⊤) :
    Tendsto (fun l : ℝ => l^5 * (capG f l - SharpRisk.sharpC *
      ∫ x in (0:ℝ)..1, (f x * |deriv f x|)^(2/3:ℝ))) atTop atTop := by
  obtain ⟨c, K, hc, h1, -⟩ := hP
  refine tendsto_atTop.mpr fun b => ?_
  -- a number M with 5^5 (c M)^6 / 6^6 at least b
  obtain ⟨M, hM1, hM⟩ : ∃ M : ℝ, 1 ≤ M ∧ b ≤ 5^5*(c*M)^6/6^6 := by
    refine ⟨max 1 (b / (5^5*c^6/6^6)), le_max_left _ _, ?_⟩
    set M := max 1 (b / (5^5*c^6/6^6))
    have h3 : b / (5^5*c^6/6^6) ≤ M := le_max_right _ _
    have h4 : 1 ≤ M := le_max_left _ _
    have h5 : M ≤ M^6 := le_self_pow₀ h4 (by norm_num)
    rw [div_le_iff₀ (by positivity)] at h3
    refine h3.trans ((mul_le_mul_of_nonneg_right h5 (by positivity)).trans_eq (by ring))
  filter_upwards [cap_gain_ge hc.le h1 h (zero_le_one.trans hM1)
    (by rw [hQ]; exact ENNReal.ofReal_lt_top), eventually_gt_atTop 0] with l h2 hl
  refine hM.trans (le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ l^5)))
  field_simp



theorem priceU_order_upper : ∃ K : ℝ, 0 ≤ K ∧
    ∀ s, 0 < s → priceU s - sharpC ≤ K*s^(5/6:ℝ) := by
  obtain ⟨K, hk⟩ := priceP_order_upper
  refine ⟨max K 0, le_max_right _ _, fun s hs => ?_⟩
  exact ((sub_le_sub (priceU_le_priceP hs.le) (le_refl sharpC)).trans (hk s hs)).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))

/-- Unconditional upper bound at every positive ratio. -/
theorem cap_order_upper : ∃ K : ℝ, ∀ f, H1Density f → budgetQ f ≠ ⊤ →
    ∀ l : ℝ, 0 < l → capG f l - sharpC *
      (∫ x in (0:ℝ)..1, (f x * |deriv f x|)^(2/3:ℝ)) ≤ K * (budgetQ f).toReal^6 / l^5 := by
  obtain ⟨K,hK,hp⟩ := priceU_order_upper
  exact ⟨_, fun _ h hQ _ hl => cap_gain_le hp hK h hQ hl⟩

/-- The lower comparison required from grouping six consecutive packets. -/
def SixComparison : Prop :=
  ∃ A : ℝ, 0 ≤ A ∧ ∀ s : ℝ, 0 < s → s ≤ 1 → priceP s - A*s ≤ priceU (5*s)

/-- Rescale by a fixed sixth power to absorb the linear remainder uniformly. -/
theorem priceU_order_of_six (six : SixComparison) :
    ∃ c K : ℝ, 0 < c ∧ (∀ s : ℝ, 0 < s → s ≤ 1 →
        c * s^(5/6:ℝ) ≤ priceU s - sharpC) ∧
      ∀ s : ℝ, 0 < s → priceU s - sharpC ≤ K * s^(5/6:ℝ) := by
  obtain ⟨A,hA,hcmp⟩ := six
  obtain ⟨c,hc,hlo⟩ := priceP_order_lower
  obtain ⟨K,_,hup⟩ := priceU_order_upper
  let d := min (1/5 : ℝ) (c/(2*(A+1)))
  have hd : 0 < d := by unfold d; positivity
  have h5 : d ≤ 1/5 := min_le_left _ _
  have ha := (le_div_iff₀ (by positivity : 0 < 2*(A+1))).mp
    (show d ≤ c/(2*(A+1)) from min_le_right _ _)
  refine ⟨c/2*d^5, K, by positivity, fun s hs hs1 => ?_, hup⟩
  let u := s^(1/6:ℝ)
  have hu : 0 < u := by unfold u; positivity
  have hu1 : u ≤ 1 := Real.rpow_le_one hs.le hs1 (by norm_num)
  have he : u^6 = s := by
    unfold u
    rw [← Real.rpow_natCast, ← Real.rpow_mul hs.le]
    norm_num
  have hd6 : d^6 ≤ d := pow_le_of_le_one hd.le (by linarith) (by norm_num)
  have hle : 5*(d*u)^6 ≤ s := by
    rw [mul_pow, he, ← mul_assoc]
    exact mul_le_of_le_one_left hs.le (by linarith)
  have hp := hlo ((d*u)^6) (by positivity) (by linarith)
  rw [pow_five_six (by positivity)] at hp
  have hm := (hcmp _ (by positivity) (show (d*u)^6 ≤ 1 by linarith)).trans
    (priceU_mono (by show 0 ≤ _; positivity) hs.le hle)
  have herr : A * (d*u) ≤ c/2 := by
    have := mul_le_mul_of_nonneg_left hu1 (show 0 ≤ A*d by positivity)
    nlinarith
  rw [← he, pow_five_six hu.le, he]
  linarith only [hm, hp, mul_le_mul_of_nonneg_right herr (show 0 ≤ (d*u)^5 by positivity)]

end OracleCount.PseudoRegular
