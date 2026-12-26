module

public import PseudoRegular.ThinEnvelopeMean
public import PseudoRegular.UnitMax
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Set Filter Real TopologicalSpace
open scoped NNReal Topology
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

local notation "I" => unitInterval
local notation "Path" => C(I, ℝ)

variable {r upper : Bool} {N x η ε δ : ℝ} {X v : Path}

theorem thinEnvCap_pos (hN : 0 < N) : 0 < thinEnvCap N := by
  unfold thinEnvCap
  positivity

theorem thinEnvMean_nonneg (r upper : Bool) (hN : 0 < N) (hη : 0 ≤ η) (x : ℝ) :
    0 ≤ thinEnvMean r upper N η x :=
  integral_nonneg fun _ => thinEnv_nonneg r upper hN hη _

/-- A nonzero score requires the unit Brownian path to reach within
the shift radius of the level. -/
theorem thinEnvMean_tail (r upper : Bool) (hN : 0 < N) (hη : 0 ≤ η)
    (hη' : η ≤ 1) (hx : 1 ≤ |x|) :
    thinEnvMean r upper N η x ≤ thinEnvCap N * (2 * exp (-(|x|-1)^2/2)) := by
  let S := {X : Path | |x|-1 ≤ ‖X‖}
  have hs : MeasurableSet S := measurableSet_le measurable_const measurable_id.norm
  have hi : Integrable (S.indicator (1 : Path → ℝ)) unitBrownianLaw :=
    (integrable_const (1:ℝ)).indicator hs
  refine (integral_mono (thinEnv_shift_integrable r upper hN hη x unitBrownianLaw)
    (hi.const_mul (thinEnvCap N)) ?_).trans ?_
  · intro X
    dsimp only
    by_cases he : X ∈ S
    · rw [indicator_of_mem he,Pi.one_apply,mul_one]
      exact thinEnv_le_cap r upper hN hη _
    have hn : ¬ |x|-1 ≤ ‖X‖ := he
    rw [indicator_of_notMem he, mul_zero, thinEnv_vanish r upper hN hη
      (show ‖X‖+η < |x| by linarith)]
  rw [integral_const_mul,integral_indicator_one hs]
  exact mul_le_mul_of_nonneg_left (unitBrownian_max (sub_nonneg.mpr hx)) (thinEnvCap_pos hN).le

theorem thinEnvMean_tail_small (r upper : Bool) (hN : 0 < N) (he : 0 < ε)
    (hη : 0 ≤ η) (hη' : η ≤ 1) (hx : 6 ≤ |x|)
    (hx' : log (thinEnvCap N * 2 / ε) ≤ |x|) :
    |thinEnvMean r upper N η x - thinMean r N x| ≤ ε * exp (-|x|) := by
  have hp := thinEnvCap_pos hN
  have he1 : thinEnvCap N * 2 ≤ ε * exp |x| := by
    rw [mul_comm ε]
    exact (div_le_iff₀ he).mp ((log_le_iff_le_exp (by positivity)).mp hx')
  have he2 : thinEnvCap N * (2 * exp (-(|x|-1)^2/2)) ≤ ε * exp (-|x|) := by
    rw [← mul_assoc]
    refine (mul_le_mul_of_nonneg_right he1 (exp_pos _).le).trans ?_
    rw [mul_assoc,← exp_add]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by nlinarith [sq_nonneg (|x|-6)])) he.le
  have hx1 : 1 ≤ |x| := by linarith
  have hu := (thinEnvMean_tail r upper hN hη hη' hx1).trans he2
  have hv := (thinEnvMean_tail r upper hN (le_refl 0) zero_le_one hx1).trans he2
  simp only [thinEnvMean,thinEnv_zero r upper hN] at hv
  change thinMean r N x ≤ _ at hv
  rw [abs_le]
  constructor <;> linarith only [hu,hv,thinEnvMean_nonneg r upper hN hη x,thinMean_nonneg r hN x]

/-- Uniform weighted convergence of both local envelopes as the perturbation
radius decreases at a fixed positive rescaling. -/
theorem thinEnv_estimate (r upper : Bool) (hN : 0 < N) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ η : ℝ in 𝓝[>] 0, ∀ x : ℝ,
      |(∫ X, thinEnv r upper N η (ContinuousMap.const I x + X) ∂unitBrownianLaw)
        - thinMean r N x| ≤ ε * exp (-|x|) := by
  intro ε he
  let R := max 6 (log (thinEnvCap N * 2 / ε))
  filter_upwards [thinEnvMean_compact r upper hN he
    (isCompact_Icc (a := -R) (b := R)), Ioo_mem_nhdsGT (show (0:ℝ) < 1 from one_pos)]
    with η hη hη' x
  rcases le_total |x| R with hx|hx
  · exact hη x (abs_le.mp hx)
  exact thinEnvMean_tail_small r upper hN he hη'.1.le hη'.2.le
    ((le_max_left _ _).trans hx) ((le_max_right _ _).trans hx)

end OracleCount.PseudoRegular
