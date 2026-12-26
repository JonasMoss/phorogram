module

public import PseudoRegular.RunLawGain
public import PriceLimit.Law
import Mathlib.Tactic

/-! # Comparison with the excess at the same budget of bins

The six-packet estimate gives a lower bound without assuming a run price limit. -/

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular
open GeneralPilot SharpRisk Budget Tolerance PriceLimit

variable {f : ℝ → ℝ} {c b l t : ℝ}

theorem runG_le_priceG (h : H1Density f) (ht : 0 ≤ t) : runG f t ≤ priceG f t := by
  refine intervalIntegral.integral_mono_on zero_le_one (run_integrable h ht)
    (price_integrable h ht) fun x hx => ?_
  have hp := h.nonneg x hx
  exact mul_le_mul_of_nonneg_left (priceU_le_priceP (div_nonneg ht hp)) (by positivity)

theorem capG_le_budgetG (h : H1Density f) (hl : 0 < l) : capG f l ≤ budgetG f l :=
  ciSup_le fun t => (sub_le_sub (runG_le_priceG h t.2) (le_refl (l*t.1))).trans
    (budgetG_ge h hl t.2)

/-- The error linear in price is negligible after rescaling. -/
theorem five_price_lower (hP : PriceLaw c) (hb : b < c) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, b * s^(5/6:ℝ) ≤ priceU (5*s) - sharpC := by
  obtain ⟨A, -, hA⟩ := six_comparison
  have ht : Tendsto (fun s : ℝ => A * s^(1/6:ℝ)) (𝓝[>] 0) (𝓝 0) := by
    have hm : Tendsto (fun s : ℝ => s^(1/6:ℝ)) (𝓝[>] 0) (𝓝 0) := by
      simpa using (tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi 0)
        (continuousAt_id.tendsto.rpow_const (p := 1/6) (Or.inr (by norm_num))) :
          Tendsto (fun s : ℝ => s^(1/6:ℝ)) (𝓝[>] 0) (𝓝 ((0:ℝ)^(1/6:ℝ))))
    simpa using hm.const_mul A
  have hh := Filter.Tendsto.sub hP ht
  rw [sub_zero] at hh
  filter_upwards [hh.eventually_const_lt hb, self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds one_pos)] with s hs hp hs1
  have hp' : 0 < s := hp
  have h1 := mul_le_mul_of_nonneg_right hs.le (show 0 ≤ s^(5/6:ℝ) by positivity)
  rw [sub_mul, mul_right_comm, ← Real.rpow_add hp', neg_add_cancel, Real.rpow_zero,
    one_mul, mul_assoc, ← Real.rpow_add hp', show (1/6:ℝ)+5/6 = 1 by norm_num,
    Real.rpow_one] at h1
  linarith [hA s hp' hs1]

/-- Restrict the gain to densities bounded away from zero, as in `extra_ge`. -/
theorem five_gain_lower (hP : PriceLaw c) (hb : 0 ≤ b) (hbc : b < c)
    (h : H1Density f) {M : ℝ} (hMQ : ENNReal.ofReal M < budgetQ f) :
    ∃ t₁ : ℝ, 0 < t₁ ∧ ∀ t, 0 < t → t ≤ t₁ →
      b * M * t^(5/6:ℝ) ≤ runG f (5*t) - runG f 0 := by
  obtain ⟨r, hr, hp⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 (five_price_lower hP hbc)
  change 0 < r at hr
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
  refine ⟨r * (1/((k:ℝ)+1)), by positivity, fun t ht htk => ?_⟩
  have h1 : ENNReal.ofReal (b * t^(5/6:ℝ)) * ENNReal.ofReal M ≤
      ENNReal.ofReal (runG f (5*t) - runG f 0) := by
    refine (mul_le_mul_right hk.le _).trans ?_
    rw [extra_lintegral h (by positivity : 0 ≤ 5*t), ← lintegral_const_mul'' _ ((qDens_ae h).indicator (hS k))]
    refine setLIntegral_mono' measurableSet_Ioc fun x hx => ?_
    have hx' := Ioc_subset_Icc_self hx
    by_cases h0 : x ∈ {x | 1/((k:ℝ)+1) ≤ ext f x}
    · simp only [indicator_of_mem h0]
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [mem_ofPred_eq, ext_eq hx'] at h0
      have hf : 0 < f x := lt_of_lt_of_le (by positivity) h0
      have h2 := hp (show t / f x ∈ Ioc 0 r from ⟨div_pos ht hf,
        (div_le_iff₀ hf).mpr (htk.trans (mul_le_mul_of_nonneg_left h0 hr.le))⟩)
      simp only [mem_ofPred_eq, ← mul_div_assoc] at h2
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h2
        (by positivity : 0 ≤ (f x * |deriv f x|)^(2/3:ℝ)))
      rw [mul_left_comm, weight_eq (abs_nonneg _) hf ht.le, qDens]; ring
    · simp only [indicator_of_notMem h0, mul_zero, zero_le]
  rw [← ENNReal.ofReal_mul (by positivity)] at h1
  have h3 : 0 ≤ runG f (5*t) - runG f 0 :=
    sub_nonneg.2 (runG_mono h (mem_Ici.2 le_rfl) (by show 0 ≤ 5*t; positivity) (by positivity))
  have h2 := (ENNReal.ofReal_le_ofReal_iff h3).mp h1
  linarith

/-- Dualize the lower bound using a witness for the bin budget `5*l`. -/
theorem five_cap_lower (hP : PriceLaw c) (hb : 0 < b) (hbc : b < c)
    (h : H1Density f) {M : ℝ} (hM : 0 < M) (hMQ : ENNReal.ofReal M < budgetQ f) :
    ∀ᶠ l : ℝ in atTop, (b*M)^6 / 6^6 ≤ l^5 * (capG f l - oracleC f) := by
  obtain ⟨r, hr, hg⟩ := five_gain_lower hP hb.le hbc h hMQ
  have hlim : Tendsto (fun l : ℝ => (b*M/6/l)^6) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := b*M/6)).div_atTop tendsto_id).pow 6
  filter_upwards [hlim.eventually_le_const hr, eventually_gt_atTop 0] with l hs hl
  rw [show b*M/6/l = 5*(b*M)/(6*(5*l)) by field_simp] at hs
  have ht : 0 < (5*(b*M)/(6*(5*l)))^6 := by positivity
  have hu := capG_gain_ge h hl (mul_nonneg (by norm_num : (0:ℝ) ≤ 5) ht.le)
  have hm := max_five_six (mul_nonneg hb.le hM.le) (show 0 < 5*l by positivity)
  have he : (b*M)^6 / 6^6 = l^5 * (5^5*(b*M)^6/(6^6*(5*l)^5)) := by field_simp
  rw [he]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  unfold oracleC
  linarith [hg _ ht hs]

/-- The excess ratio is eventually above each a < 1/5^5 and at most one, unconditionally. -/
theorem excess_ratio_bounds (h : H1Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1)
    (hQ : budgetQ f ≠ ⊤) {a : ℝ} (ha : a < 1/5^5) :
    ∀ᶠ l : ℝ in atTop, (capG f l - oracleC f) / (budgetG f l - oracleC f) ∈ Ioc a 1 := by
  obtain ⟨c, hc, hP⟩ := exists_priceLaw
  have hq := q_pos h hne hQ
  let Q := (budgetQ f).toReal
  let D := 5^5/6^6 * c^6 * Q^6
  have hD : 0 < D := by unfold D Q; positivity
  have hF : Tendsto (fun θ : ℝ => ((θ*c)*(θ*Q))^6 / 6^6) (𝓝 1) (𝓝 ((c*Q)^6 / 6^6)) := by
    simpa using (show Continuous (fun θ : ℝ => ((θ*c)*(θ*Q))^6 / 6^6) by fun_prop).tendsto 1
  have ht : a * D < (c*Q)^6 / 6^6 := by
    refine (mul_lt_mul_of_pos_right ha hD).trans_eq ?_
    unfold D
    ring
  obtain ⟨θ, hθ, hp, hs⟩ := (((hF.eventually_const_lt ht).filter_mono
    nhdsWithin_le_nhds).and (Ioo_mem_nhdsLT zero_lt_one)).exists
  have hm : ENNReal.ofReal (θ*Q) < budgetQ f :=
    (ENNReal.ofReal_lt_iff_lt_toReal (mul_nonneg hp.le hq.le) hQ).mpr
      (mul_lt_of_lt_one_left hq hs)
  have hlo := five_cap_lower hP (mul_pos hp hc) (mul_lt_of_lt_one_left hc hs) h
    (mul_pos hp hq) hm
  have hbin := few_limit hP h hne hQ
  filter_upwards [hlo, hbin.eventually_const_lt hD, (hbin.const_mul a).eventually_lt_const hθ,
    eventually_gt_atTop 0] with l h1 h2 h3 hl
  have hd := pos_of_mul_pos_right h2 (by positivity)
  refine ⟨(lt_div_iff₀ hd).mpr ?_, (div_le_one hd).mpr (sub_le_sub (capG_le_budgetG h hl) le_rfl)⟩
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ l^5 by positivity)
  rw [mul_left_comm]
  exact h3.trans_le h1

end OracleCount.PseudoRegular
