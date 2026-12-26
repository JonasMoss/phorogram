module

public import RegularSecond.Aggregate.PhaseExact

/-! # A polynomial bound on the probability that a distant count competes -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Aggregate.Phases
open LineGap

variable {f f' : ℝ → ℝ}


private theorem small_scales (hf : LineH1 univ f f') {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᶠ n : ℕ in atTop, lineScale f f' n ≤
      (ρ * (lineCount f' n / n)) * (n:ℝ)^(-(1/400):ℝ) ∧
      LineGap.gapScale f' n < ρ * (lineCount f' n / n) := by
  let F := √(∫ x, f x ^ 2)
  have hF : 0 ≤ F := sqrt_nonneg _
  filter_upwards [big_ev domain hf (le_max_left 1 (max (F/ρ) (2/ρ)))]
    with n ⟨x,h⟩
  let M := lineCount f' n
  have hx := h.x0
  have hn := h.n0
  have hm : 0 < M := h.m0
  have h1 := h.x1
  have hs : 0 < √M := by positivity
  have hM : M ≤ n := h.high.trans (h.pow ▸ pow_le_pow_right₀ h1 (by norm_num : 34 ≤ 100))
  have hl : √(log M) ≤ x := sqrt_le_iff.mpr ⟨hx.le, (log_le_log hm hM).trans
    (h.lx.trans (le_self_pow₀ h1 (by norm_num)))⟩
  have hF' : F ≤ ρ*x := by
    rw [mul_comm]
    exact (div_le_iff₀ hρ).mp ((le_max_left _ _).trans ((le_max_right _ _).trans h.large))
  have h2 : 2 ≤ ρ*x := by
    rw [mul_comm]
    exact (div_le_iff₀ hρ).mp ((le_max_right _ _).trans ((le_max_right _ _).trans h.large))
  have h3 : x^3 ≤ √M := (pow_le_pow_right₀ h1 (by norm_num : 3 ≤ 16)).trans h.sqrt_m.1
  have h4 : (n:ℝ)^(1/400:ℝ) ≤ x := by
    rw [h.pow,← rpow_natCast_mul hx.le]
    exact rpow_le_self_of_one_le h1 (by norm_num)
  constructor
  · rw [lineScale, sqrt_mul hm.le, rpow_neg hn.le, ← div_eq_mul_inv,
      le_div_iff₀ (by positivity), div_mul_eq_mul_div,← mul_div_assoc, div_le_div_iff_of_pos_right hn]
    calc
      _ ≤ ρ*x * (√M * x) * x := by gcongr
      _ = ρ * (x^3 * √M) := by ring
      _ ≤ ρ * (√M * √M) := by gcongr
      _ = _ := by rw [mul_self_sqrt hm.le]
  · rw [LineGap.gapScale, mul_comm (n:ℝ), ← div_div, ← mul_div_assoc, div_lt_div_iff_of_pos_right hn]
    have h5 : 1 ≤ √(log n) := Real.one_le_sqrt.mpr h.log1
    have h6 : 1 < ρ * √M := lt_of_lt_of_le (by norm_num : (1:ℝ) < 2)
      (h2.trans (mul_le_mul_of_nonneg_left ((le_self_pow₀ h1 (by norm_num : 3 ≠ 0)).trans h3) hρ.le))
    calc
      _ ≤ √M := div_le_self hs.le h5
      _ < ρ * √M * √M := lt_mul_of_one_lt_left hs h6
      _ = _ := by rw [mul_assoc,mul_self_sqrt hm.le]

/-- The anchored rounded reference is sufficiently good with polynomial confidence. -/
theorem reference_rate (hf : LineH1 univ f f') {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᶠ n : ℕ in atTop, sampleLaw f n {X | (3/2 + ρ) * (lineCount f' n / n) ≤
      bestLoss eightGrids f X + LineGap.gapScale f' n} ≤
      ENNReal.ofReal ((n:ℝ)^(-(1/400):ℝ)) := by
  let d := ρ / 4
  have hd : 0 < d := by unfold d; positivity
  filter_upwards [hf.loss_dev domain one_pos,ref_bias domain hf hd,small_scales hf hd,
    hf.scale_facts domain (1/d)] with n hdev hb hsc ⟨hn,hM,hdM,_,_⟩
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  set M := lineCount f' n
  have hm : 0 < M := by linarith
  have hj := Nat.ceil_pos.mpr hm
  have hj' : (0:ℝ) < ⌈M⌉₊ := by exact_mod_cast hj
  have hu := Nat.ceil_lt_add_one hm.le
  have hprob := (hf.weak domain).isProbability_sample n
  let H : ℝ := 1 / ⌈M⌉₊
  have hh : 0 < H := by unfold H; positivity
  obtain ⟨hi,he⟩ := hdev H 0 hh (by unfold H; rw [one_div_one_div]; linarith)
  have hr : risk f n H 0 ≤ (3/2 + 2*d) * (M/n) := by
    refine (risk_le_weak (hf.weak domain) hh hn).trans ?_
    have ht : 1 ≤ M*d := (div_le_iff₀ hd).mp hdM
    have hc : 1 / (n * H) ≤ (1+d) * (M/n) := by
      rw [show 1 / (n * H) = (⌈M⌉₊:ℝ) / n by unfold H; field_simp,
        ← mul_div_assoc,div_le_div_iff_of_pos_right hn']
      linarith
    linarith
  let t := d * (M/n)
  have ht : 0 < t := by unfold t; positivity
  let E := {X : Fin n → ℝ | t ≤ |loss f H 0 X - risk f n H 0|}
  have hE : t * (sampleLaw f n).real E ≤ t * (n:ℝ)^(-(1/400):ℝ) :=
    (mul_meas_ge_le_integral_of_nonneg (.of_forall fun _ => abs_nonneg _) hi t).trans
      (he.trans (by rw [one_mul]; exact hsc.1))
  refine (measure_mono (t := E) ?_).trans ?_
  · intro X hX
    have hmin := bestLoss_eight_le (f := f) X hj 0
    simp only [edge, Fin.val_zero, Nat.cast_zero, zero_div] at hmin
    change bestLoss eightGrids f X ≤ loss f H 0 X at hmin
    change (3/2+ρ)*(M/n) ≤ _ at hX
    have hg := hsc.2
    change t ≤ |loss f H 0 X - risk f n H 0|
    apply le_trans _ (le_abs_self _)
    unfold t d at *
    linarith only [hr,hg,hX,hmin]
  · rw [← ofReal_measureReal (μ := sampleLaw f n) (s := E)]
    exact ENNReal.ofReal_le_ofReal (le_of_mul_le_mul_left hE ht)

end OracleCount.RegularSecond.Aggregate.Phases
