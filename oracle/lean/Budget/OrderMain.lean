module

public import Budget.OrderGain
import Mathlib.Tactic

/-! # The price of few bins has order l^{-5}

The two theorems have the order s^(5/6) of P(s) - P(0) as a hypothesis. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.Budget
open GeneralPilot SharpRisk

variable {f : ℝ → ℝ} {l c K : ℝ}

/-- The upper bound for one density. -/
theorem budget_gain_le (hP : ∀ s : ℝ, 0 < s → priceP s - SharpRisk.sharpC ≤ K * s^(5/6:ℝ))
    (hK : 0 ≤ K) (h : H1Density f) (hQ : budgetQ f ≠ ⊤) (hl : 0 < l) :
    budgetG f l - SharpRisk.sharpC * (∫ x in (0:ℝ)..1, (f x * |deriv f x|)^(2/3:ℝ)) ≤
      5^5*K^6/6^6 * (budgetQ f).toReal^6 / l^5 := by
  have hq : 0 ≤ (budgetQ f).toReal := ENNReal.toReal_nonneg
  refine budgetG_gain_le fun t ht => ?_
  have h1 := gain_le hP hK h hQ ht
  have h2 := sup_five_six (mul_nonneg hK hq) hl ht
  have h3 : 5^5*(K*(budgetQ f).toReal)^6/(6^6*l^5) =
      5^5*K^6/6^6 * (budgetQ f).toReal^6 / l^5 := by field_simp
  linarith

/-- The lower bound for one density, with a number M below Q. -/
theorem budget_gain_ge (hc : 0 ≤ c)
    (hP : ∀ s : ℝ, 0 < s → s ≤ 1 → c * s^(5/6:ℝ) ≤ priceP s - SharpRisk.sharpC)
    (h : H1Density f) {M : ℝ} (hM : 0 ≤ M) (hMQ : ENNReal.ofReal M < budgetQ f) :
    ∀ᶠ l : ℝ in atTop, 5^5*(c*M)^6/(6^6*l^5) ≤
      budgetG f l - SharpRisk.sharpC * ∫ x in (0:ℝ)..1, (f x * |deriv f x|)^(2/3:ℝ) := by
  obtain ⟨t₁, ht₁, hg⟩ := gain_ge hc hP h hMQ
  have hA : 0 ≤ c*M := mul_nonneg hc hM
  have hlim : Tendsto (fun l : ℝ => (5*(c*M)/6/l)^6) atTop (𝓝 0) := by
    have h1 := (tendsto_const_nhds (x := 5*(c*M)/6)).div_atTop tendsto_id (l := atTop) (α := ℝ)
    simpa using h1.pow 6
  filter_upwards [hlim.eventually_le_const ht₁, eventually_gt_atTop 0] with l h1 hl
  rw [div_div] at h1
  have ht : 0 ≤ (5*(c*M)/(6*l))^6 := by positivity
  refine le_trans ?_ (budgetG_gain_ge h hl ht)
  rw [← max_five_six hA hl]
  rcases ht.eq_or_lt with h2 | h2
  · rw [← h2, Real.zero_rpow (by norm_num)]; simp
  · linarith [hg _ h2 h1]

/-- **(4) The price of few bins has order l^{-5}**, if P(s) - P(0) has order s^(5/6). The constants
do not depend on f. -/
theorem budget_order_of
    (hP : ∃ c K : ℝ, 0 < c ∧ (∀ s : ℝ, 0 < s → s ≤ 1 →
        c * s^(5/6:ℝ) ≤ priceP s - SharpRisk.sharpC) ∧
      ∀ s : ℝ, 0 < s → priceP s - SharpRisk.sharpC ≤ K * s^(5/6:ℝ)) :
    ∃ c K : ℝ, 0 < c ∧ ∀ f : ℝ → ℝ, H1Density f →
    (∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) → budgetQ f ≠ ⊤ →
      (∀ᶠ l : ℝ in atTop, c * (budgetQ f).toReal^6 / l^5 ≤
        budgetG f l - SharpRisk.sharpC * ∫ x in (0:ℝ)..1, (f x * |deriv f x|)^(2/3:ℝ)) ∧
      ∀ l : ℝ, 0 < l → budgetG f l - SharpRisk.sharpC *
        ∫ x in (0:ℝ)..1, (f x * |deriv f x|)^(2/3:ℝ) ≤ K * (budgetQ f).toReal^6 / l^5 := by
  obtain ⟨c, K, hc, h1, h2⟩ := hP
  have hK : 0 ≤ K := by
    have h3 := (h1 1 one_pos le_rfl).trans (h2 1 one_pos)
    rw [Real.one_rpow, mul_one, mul_one] at h3
    linarith
  refine ⟨5^5*(c/2)^6/6^6, 5^5*K^6/6^6, by positivity, fun f h _ hQ => ⟨?_, fun l hl =>
    budget_gain_le h2 hK h hQ hl⟩⟩
  rcases eq_or_ne (budgetQ f) 0 with h0 | h0
  · filter_upwards [eventually_gt_atTop 0] with l hl
    rw [h0, ENNReal.toReal_zero, zero_pow (by norm_num), mul_zero, zero_div, ← priceG_free]
    exact sub_nonneg.2 (budgetG_ge_zero h hl)
  · have hq : 0 < (budgetQ f).toReal := ENNReal.toReal_pos h0 hQ
    have h3 : ENNReal.ofReal ((budgetQ f).toReal/2) < budgetQ f := by
      refine (ENNReal.ofReal_lt_iff_lt_toReal (half_pos hq).le hQ).mpr (half_lt_self hq)
    filter_upwards [budget_gain_ge hc.le h1 h (half_pos hq).le h3, eventually_gt_atTop 0]
      with l h4 hl
    refine le_of_eq_of_le ?_ h4
    field_simp

/-- **(4) If Q is infinite**, the price of few bins falls more slowly than l^{-5}. -/
theorem budget_slow_of
    (hP : ∃ c K : ℝ, 0 < c ∧ (∀ s : ℝ, 0 < s → s ≤ 1 →
        c * s^(5/6:ℝ) ≤ priceP s - SharpRisk.sharpC) ∧
      ∀ s : ℝ, 0 < s → priceP s - SharpRisk.sharpC ≤ K * s^(5/6:ℝ))
    (h : H1Density f) (hQ : budgetQ f = ⊤) :
    Tendsto (fun l : ℝ => l^5 * (budgetG f l - SharpRisk.sharpC *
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
  filter_upwards [budget_gain_ge hc.le h1 h (zero_le_one.trans hM1)
    (by rw [hQ]; exact ENNReal.ofReal_lt_top), eventually_gt_atTop 0] with l h2 hl
  refine hM.trans (le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ l^5)))
  field_simp

end OracleCount.Budget
