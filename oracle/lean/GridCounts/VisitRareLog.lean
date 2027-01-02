module

public import GridCounts.VisitRareTransfer
import Mathlib.Tactic

/-! # A logarithmic envelope on a local region

For oracle/notes/ratio-one-general.md, §3, Lemma 2(i). The logarithm
of a local partition function with Poisson mean at most one controls
all its exponential lower bounds. Each fixed moment is bounded uniformly
in the sample size and the region.
-/

open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

theorem region_log_envelope :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, 0 < n → ∀ {A : Set ℝ}, MeasurableSet A →
      uniformTime.real A ≤ 1/2 → ∀ f : Batch → ℝ≥0∞, Measurable[regionField A] f →
      (∫⁻ w, f w ∂poissonSample uniformTime n) ≤ 1 →
    ∃ Z : (Fin n → ℝ) → ℝ, Measurable Z ∧ (∀ X, 0 ≤ Z X) ∧
      (∀ p : ℕ, Integrable (fun X => Z X ^ p) (iidLaw linearLaw n) ∧
        (∫ X, Z X ^ p ∂iidLaw linearLaw n) ≤ (p.factorial : ℝ) * (1+C)) ∧
      ∀ᵐ X ∂iidLaw linearLaw n, ∀ t : ℝ,
        ENNReal.ofReal (exp t) ≤ f (sampleTimes n X) → t ≤ Z X := by
  obtain ⟨C,hC,h⟩ := region_integral_transfer
  refine ⟨C,hC,?_⟩
  intro n hn A hA hp f hf hb
  have hm : Measurable f := hf.mono (region_le hA) le_rfl
  have hfin : ∫⁻ w, f w ∂poissonSample uniformTime n ≠ ⊤ := (hb.trans_lt (by simp)).ne
  have hae := ae_lt_top hm hfin
  have hi := integrable_toReal_of_lintegral_ne_top hm.aemeasurable hfin
  obtain ⟨hi',hbound⟩ := h n hn hA hp (fun w => (f w).toReal) hf.ennreal_toReal
    (fun _ => ENNReal.toReal_nonneg) hi
  rw [integral_toReal hm.aemeasurable hae] at hbound
  have hr := ENNReal.toReal_mono (by simp) hb
  rw [ENNReal.toReal_one] at hr
  let W := fun X => (f (sampleTimes n X)).toReal
  have hw (X) : 0 ≤ W X := ENNReal.toReal_nonneg
  have hW : ∫ X, W X ∂iidLaw linearLaw n ≤ C :=
    hbound.trans (mul_le_of_le_one_right (zero_le_one.trans hC) hr)
  let Z := fun X => log (1+W X)
  have hmZ : Measurable Z :=
    (measurable_const.add (hm.ennreal_toReal.comp (measurable_sampleTimes n))).log
  have hZ (X) : 0 ≤ Z X := log_nonneg (le_add_of_nonneg_right (hw X))
  refine ⟨Z,hmZ,hZ,?_,?_⟩
  · intro p
    let R := fun X => (p.factorial:ℝ)*(1+W X)
    have hR : Integrable R (iidLaw linearLaw n) := ((integrable_const 1).add hi').const_mul _
    have hle (X) : Z X ^ p ≤ R X := by
      have hz := Real.pow_div_factorial_le_exp _ (hZ X) p
      rw [show exp (Z X) = 1+W X from exp_log (by linarith [hw X])] at hz
      exact (div_le_iff₀' (by positivity : 0 < (p.factorial:ℝ))).mp hz
    have hZi : Integrable (fun X => Z X ^ p) (iidLaw linearLaw n) :=
      hR.mono' (hmZ.pow_const _).aestronglyMeasurable
        (ae_of_all _ fun X => by
          rw [Real.norm_of_nonneg (pow_nonneg (hZ X) p)]
          exact hle X)
    refine ⟨hZi,(integral_mono hZi hR hle).trans ?_⟩
    unfold R
    rw [integral_const_mul,integral_add (integrable_const _) hi',integral_const,probReal_univ,one_smul]
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hW) (by positivity)
  · filter_upwards [ae_sampleTimes hn hae] with X hX t ht
    have ht' : exp t ≤ W X := (ENNReal.ofReal_le_iff_le_toReal hX.ne).mp ht
    exact (le_log_iff_exp_le (by linarith [hw X] : 0 < 1+W X)).mpr
      (ht'.trans (le_add_of_nonneg_left zero_le_one))

end OracleCount.GridCone
