module
public import Information.Threshold
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The KMT exponential tail gives a quantitative L² discrepancy bound.
The discrepancy here is on the count scale before normalization. -/
open MeasureTheory Filter Real
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.HaarRisk
open Information

def kmtTail (C c : ℝ) := 2*C * (exp (-c) * (1 + exp (-c)) / (1 - exp (-c)) ^ 3)

def kmtRate (C c : ℝ) (n : ℕ) :=
  (2 * (C * log n + 2)^2 + kmtTail C c) / widthScale n ^ 2

theorem kmtRate_tendsto (C c : ℝ) : Tendsto (kmtRate C c) atTop (𝓝 0) := by
  have hm : Tendsto widthScale atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : 0 < (1/3:ℝ))).comp tendsto_natCast_atTop_atTop
  have hl : Tendsto (fun n : ℕ => log n / widthScale n) atTop (𝓝 0) :=
    ((isLittleO_log_rpow_atTop (by norm_num : 0 < (1/3:ℝ))).tendsto_div_nhds_zero).comp
      tendsto_natCast_atTop_atTop
  have h := ((((hl.const_mul C).add (hm.const_div_atTop 2)).pow 2).const_mul 2).add
    (((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp hm).const_div_atTop (kmtTail C c))
  norm_num [Function.comp_def] at h
  refine h.congr fun n => ?_
  unfold kmtRate
  rw [add_div,mul_div_assoc,← div_pow,add_div,mul_div_assoc]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {D : Ω → ℝ} {C c : ℝ}

private theorem tail_aux {a : ℝ} (ha : 0 ≤ a) (hC : 0 ≤ C) (hc : 0 < c)
    (hD : Measurable D) (hpos : ∀ ω, 0 ≤ D ω)
    (ht : ∀ x : ℝ, 0 ≤ x → μ.real {ω | a + x < D ω} ≤ C * exp (-c*x)) :
    Integrable (fun ω => D ω ^ 2) μ ∧
      (∫ ω, D ω ^ 2 ∂μ) ≤ 2 * (a+2)^2 + kmtTail C c := by
  let S := fun k : ℕ => {ω | a+k < D ω}
  have hs (k : ℕ) : MeasurableSet (S k) := measurableSet_lt measurable_const hD
  let Y := fun k : ℕ => (S k).indicator (fun _ => ENNReal.ofReal (2 * (k:ℝ)^2))
  have hy (k) : Measurable (Y k) := measurable_const.indicator (hs k)
  have hdom (ω : Ω) : ENNReal.ofReal (D ω ^ 2) ≤
      ENNReal.ofReal (2*(a+2)^2) + ∑' k, Y k ω := by
    by_cases h : D ω ≤ a+2
    · refine le_add_right (ENNReal.ofReal_le_ofReal ?_)
      nlinarith [pow_le_pow_left₀ (hpos ω) h 2,sq_nonneg (a+2)]
    let k := ⌊D ω - a - 1⌋₊
    have hk : (k:ℝ) ≤ D ω - a - 1 := Nat.floor_le (by linarith)
    have hk' : D ω - a - 1 < (k:ℝ)+1 := Nat.lt_floor_add_one _
    refine le_trans ?_ (add_le_add le_rfl (le_tsum (f := fun j => Y j ω) k))
    have hm : ω ∈ S k := by change a+k < D ω; linarith
    rw [show Y k ω = _ from Set.indicator_of_mem hm _,← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    nlinarith [sq_nonneg (a+2-k),pow_le_pow_left₀ (hpos ω)
      (show D ω ≤ a+2+k by linarith) 2]
  have hr : ‖exp (-c)‖ < 1 := by
    rw [Real.norm_eq_abs,abs_of_pos (exp_pos _),exp_lt_one_iff]
    exact neg_neg_of_pos hc
  have hsum := (hasSum_sq_mul_geometric_of_norm_lt_one hr).mul_left (2*C)
  have hn : 0 ≤ kmtTail C c := by
    rw [Real.norm_eq_abs,abs_of_pos (exp_pos _)] at hr
    have := sub_pos.mpr hr
    unfold kmtTail
    positivity
  have hle : (∫⁻ ω, ENNReal.ofReal (D ω ^ 2) ∂μ) ≤
      ENNReal.ofReal (2*(a+2)^2 + kmtTail C c) := by
    refine (lintegral_mono hdom).trans ?_
    rw [lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one,
      ENNReal.ofReal_add (by positivity) hn,lintegral_tsum fun k => (hy k).aemeasurable]
    refine add_le_add le_rfl ?_
    unfold kmtTail
    rw [← hsum.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hsum.summable]
    refine tsum_le_tsum fun k => ?_
    dsimp [Y]
    rw [lintegral_indicator (hs k),setLIntegral_const,← ENNReal.ofReal_toReal (measure_ne_top μ (S k)),
      ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have h := mul_le_mul_of_nonneg_left (ht k (by positivity)) (by positivity : 0 ≤ 2*(k:ℝ)^2)
    rw [mul_comm (-c),Real.exp_natCast_mul] at h
    exact h.trans_eq (by ring)
  have hd : AEStronglyMeasurable (fun ω => D ω ^ 2) μ := (hD.pow_const _).aestronglyMeasurable
  have hp : 0 ≤ᵐ[μ] (fun ω => D ω ^ 2) := Eventually.of_forall fun ω => sq_nonneg _
  refine ⟨⟨hd,(hasFiniteIntegral_iff_ofReal hp).mpr (hle.trans_lt ENNReal.ofReal_lt_top)⟩,?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hp hd]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq (ENNReal.toReal_ofReal (by positivity))

theorem kmt_rate {n : ℕ} (hn : 0 < n) (hC : 0 ≤ C) (hc : 0 < c)
    (hD : Measurable D) (hpos : ∀ ω, 0 ≤ D ω)
    (ht : ∀ x : ℝ, 0 ≤ x → μ.real {ω | C * log n + x < D ω} ≤ C * exp (-c*x)) :
    Integrable (fun ω => D ω ^ 2) μ ∧
      (∫ ω, (widthScale n * widthScale n / n * D ω)^2 ∂μ) ≤ kmtRate C c n := by
  have hlog : 0 ≤ log n := log_nonneg (by exact_mod_cast hn)
  obtain ⟨hi,h⟩ := tail_aux (mul_nonneg hC hlog) hC hc hD hpos ht
  have hm : 0 < widthScale n := by unfold widthScale; positivity
  have heq : widthScale n * widthScale n / n = 1 / widthScale n := by
    rw [← scale_cube]
    field_simp
  refine ⟨hi,?_⟩
  simp only [heq,mul_pow,integral_const_mul,inv_pow,one_div,kmtRate]
  rw [← div_eq_inv_mul]
  exact div_le_div_of_nonneg_right h (sq_nonneg _)

end OracleCount.HaarRisk
