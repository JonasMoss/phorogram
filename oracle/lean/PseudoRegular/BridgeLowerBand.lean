module

public import PseudoRegular.BridgeLowerLaw
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Set Filter Real
open scoped NNReal Real
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

variable {D c r : ℝ} {v : ℝ≥0}

private theorem peak_upper (hD : 0 < D) (hv : D/16 ≤ (v:ℝ)) (x : ℝ) :
    gaussianPDFReal 0 v x ≤ 4/√D := by
  have h1 : 0 < (v:ℝ) := by linarith
  have h2 : 0 < √(2 * π * (v:ℝ)) := by positivity
  rw [gaussianPDFReal]
  refine (mul_le_of_le_one_right (by positivity)
    (exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg x]) (by positivity)))).trans ?_
  rw [inv_eq_one_div, div_le_div_iff₀ h2 (by positivity)]
  have h3 := mul_le_mul_of_nonneg_right two_le_pi h1.le
  nlinarith [sq_sqrt hD.le, sq_sqrt (by positivity : 0 ≤ 2 * π * (v:ℝ)),
    sqrt_nonneg D,sqrt_nonneg (2 * π * (v:ℝ))]

/-- A universal positive density floor on a bounded band in standard units. -/
def bridgeFloor := exp (-200)/3

theorem bridgeFloor_pos : 0 < bridgeFloor := by unfold bridgeFloor; positivity

private theorem peak_lower (hD : 0 < D) (hv : D/16 ≤ (v:ℝ)) (hv' : (v:ℝ) ≤ D)
    {x : ℝ} (hx : |x| ≤ 5 * √D) :
    bridgeFloor / √D ≤ gaussianPDFReal 0 v x := by
  have h1 : 0 < (v:ℝ) := by linarith
  have h2 : 0 < √(2 * π * (v:ℝ)) := by positivity
  have hs : √(2 * π * (v:ℝ)) ≤ 3 * √D := by
    have h3 := mul_le_mul_of_nonneg_right pi_le_four h1.le
    nlinarith [sq_sqrt hD.le, sq_sqrt (by positivity : 0 ≤ 2 * π * (v:ℝ)),
      sqrt_nonneg D,sqrt_nonneg (2 * π * (v:ℝ))]
  have he : exp (-200) ≤ exp (-(x - 0)^2 / (2 * (v:ℝ))) := by
    rw [exp_le_exp, le_div_iff₀ (by positivity)]
    have hh := pow_le_pow_left₀ (abs_nonneg _) hx 2
    rw [sq_abs,mul_pow,sq_sqrt hD.le] at hh
    nlinarith
  rw [bridgeFloor,div_div,gaussianPDFReal,inv_mul_eq_div]
  exact div_le_div₀ (by positivity) he h2 hs

def bridgeBand (c r : ℝ) : Set ℝ := {x | |x+c| ≤ r}

private theorem band_eq : bridgeBand c r = Icc (-c-r) (-c+r) := by
  ext x
  simp only [bridgeBand,mem_ofPred_eq,abs_le,mem_Icc]
  constructor <;> rintro ⟨h1,h2⟩ <;> constructor <;> linarith

theorem bridgeBand_meas (c r : ℝ) : MeasurableSet (bridgeBand c r) := by
  rw [band_eq]
  exact measurableSet_Icc

theorem bridgeBand_upper (hD : 0 < D) (hv : D/16 ≤ v) (hr : 0 ≤ r) (c : ℝ) :
    (gaussianReal 0 v).real (bridgeBand c r) ≤ 2*r*(4/√D) := by
  have h1 : 0 < (v:ℝ) := by linarith
  have hn : v ≠ 0 := by exact_mod_cast h1.ne'
  rw [band_eq, measureReal_def, gaussianReal_apply_eq_integral _ hn,
    ENNReal.toReal_ofReal (integral_nonneg (gaussianPDFReal_nonneg _ _))]
  refine le_trans (setIntegral_mono_on (integrable_gaussianPDFReal 0 v).integrableOn
    (integrableOn_const (by simp)) measurableSet_Icc (fun x _ => peak_upper hD hv x)) ?_
  rw [setIntegral_const,Real.volume_real_Icc_of_le (by linarith),smul_eq_mul]
  exact le_of_eq (by ring)

theorem bridgeBand_lower (hD : 0 < D) (hv : D/16 ≤ v) (hv' : (v:ℝ) ≤ D)
    (hr : 0 ≤ r) (hc : |c| + r ≤ 5 * √D) :
    2*r*(bridgeFloor/√D) ≤ (gaussianReal 0 v).real (bridgeBand c r) := by
  have h1 : 0 < (v:ℝ) := by linarith
  have hn : v ≠ 0 := by exact_mod_cast h1.ne'
  have hlow : (∫ _ in Icc (-c-r) (-c+r), bridgeFloor/√D) ≤
      ∫ x in Icc (-c-r) (-c+r), gaussianPDFReal 0 v x := by
    refine setIntegral_mono_on (integrableOn_const (by simp))
      (integrable_gaussianPDFReal 0 v).integrableOn measurableSet_Icc ?_
    intro x hx
    refine peak_lower hD hv hv' ?_
    rw [abs_le]
    constructor <;> linarith [hx.1,hx.2,le_abs_self c, neg_le_abs c]
  rw [band_eq, measureReal_def, gaussianReal_apply_eq_integral _ hn,
    ENNReal.toReal_ofReal (integral_nonneg (gaussianPDFReal_nonneg _ _))]
  rw [setIntegral_const, Real.volume_real_Icc_of_le (by linarith), smul_eq_mul,
    show -c+r-(-c-r) = 2*r by ring] at hlow
  exact hlow

end OracleCount.PseudoRegular
