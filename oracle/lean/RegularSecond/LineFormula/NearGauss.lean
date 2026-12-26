module

public import RegularSecond.LineFormula.NearStable
public import RegularSecond.LineFormula.Lists

/-! # The Gaussian maximum over the nodes

The nodes are many, but each is close to a member of a list, on a long interval. The difference of
the forms has a small variance, and so does the part of a form far out. So the maximum over the
nodes is that over the list. -/

open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.LineH1
open LineFormula Upper Noise Maxima Formula
variable {f f' : ℝ → ℝ} {Ω : Set ℝ} (hΩ : Ω ∈ lineDomains) (hf : LineH1 Ω f f')
include hΩ hf

/-- **Many forms of small variance.** -/
theorem small_forms {ε A q : ℝ} (hε : 0 < ε) (hA : 0 < A) (hq : 0 ≤ q) : ∃ δ > (0:ℝ),
    ∀ᶠ n : ℕ in atTop, ∀ κ : Type, ∀ _ : Fintype κ, ∀ ι : Type, ∀ _ : Fintype ι,
    ∀ M : ι → Matrix κ κ ℝ, (Fintype.card ι : ℝ) ≤ lineCount f' n ^ A →
    (∀ i, (M i).IsSymm ∧ OpBound (M i) (q / n) ∧ gVar (M i) 0 ≤ δ * varV f f' n) →
    (normalLaw κ).real {w | ∃ i, ε * lineScale f f' n ≤ gForm (M i) 0 w} ≤ ε := by
  set d := ε / (3 * √(4 * A)) with hd
  have hd0 : 0 < d := by positivity
  refine ⟨d ^ 2, by positivity, ?_⟩
  have hpow := (tendsto_rpow_neg_atTop (show 0 < A * (1 / 2) by positivity)).comp (count_tendsto hΩ hf)
  filter_upwards [scale_facts hΩ hf 1, op_small hΩ hf q A hq hA.le
    (show 0 < 1 / 2 / 66 * d by positivity), hpow.eventually_lt_const hε]
    with n ⟨hn, hb1, _, hlb, hγ⟩ h1 h2 κ _ ι _ M hc hM
  have hV := varV_pos hΩ hf hn
  simp only [Function.comp] at h2
  have hse := scale_eq hf hn hb1
  set b := lineCount f' n
  set V := varV f f' n
  have hb0 : 0 < b := by linarith
  have hN : 1 ≤ b ^ A := one_le_rpow hb1.le hA.le
  have hσ : 0 < d * √V := by positivity
  have hmax := maxima_upper (ε := 1 / 2) ⟨by norm_num, by norm_num⟩ M (fun _ => 0) hN hc hσ
    (fun i => (hM i).1) (fun i => (hM i).2.1) (by rw [← mul_assoc]; exact h1)
    (fun i => (hM i).2.2.trans (by
      rw [mul_pow, sq_sqrt hV.le]
      have : 0 ≤ d ^ 2 * V := by positivity
      linarith)) (z := 0) le_rfl
  refine (measureReal_mono fun w hw => ?_).trans (hmax.trans ?_)
  · obtain ⟨i, hi⟩ := hw
    refine ⟨i, le_trans ?_ hi⟩
    rw [hse, add_zero, gLevel, log_rpow hb0, sqrt_div hV.le]
    have e : √(2 * (A * log b)) = √(4 * A) / √2 * √(log b) := by
      rw [← sqrt_div (by positivity), ← sqrt_mul (by positivity)]
      congr 1; ring
    rw [e, hd]
    have k1 : 0 < √(4 * A) := by positivity
    have k2 : 0 < √2 := by positivity
    refine le_of_eq_of_le (b := ε / 2 * (√V / √2 * √(log b))) (by field_simp; ring) ?_
    gcongr; linarith
  · rw [zero_mul, neg_zero, exp_zero, mul_one, ← rpow_mul hb0.le]
    refine le_of_lt (lt_of_eq_of_lt ?_ h2)
    congr 1; ring

end OracleCount.RegularSecond.LineH1
