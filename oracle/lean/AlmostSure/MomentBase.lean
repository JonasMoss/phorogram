module

public import SharpCount.ThinTree
public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-! # Moments of weighted sums

`Mom μ p M w Y` says that the p-th moment norm of Y is at most M w. Such bounds add up, by the
triangle inequality, with one constant M for all terms. -/

open MeasureTheory ProbabilityTheory Set Filter OracleCount.Dyadic
open scoped ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.AlmostSure
open GeneralPilot SharpRisk SharpCount

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p : ℕ} {M w v : ℝ} {Y Z : Ω → ℝ}

/-- The p-th moment norm of Y is at most M w. -/
def Mom (μ : Measure Ω) (p : ℕ) (M w : ℝ) (Y : Ω → ℝ) : Prop :=
  0 ≤ w ∧ AEStronglyMeasurable Y μ ∧ eLpNorm Y p μ ≤ ENNReal.ofReal (M*w)

theorem Mom.zero : Mom μ p M 0 fun _ => 0 := ⟨le_rfl, aestronglyMeasurable_const, by simp⟩

theorem Mom.add (hp : 1 ≤ p) (hM : 0 ≤ M) (hY : Mom μ p M w Y) (hZ : Mom μ p M v Z) :
    Mom μ p M (w+v) fun x => Y x + Z x := by
  obtain ⟨h1, h2, h3⟩ := hY
  obtain ⟨k1, k2, k3⟩ := hZ
  refine ⟨add_nonneg h1 k1, h2.add k2, ?_⟩
  rw [mul_add, ENNReal.ofReal_add (mul_nonneg hM h1) (mul_nonneg hM k1)]
  exact (eLpNorm_add_le (by exact_mod_cast hp)).trans (add_le_add h3 k3)

theorem Mom.mul {c : ℝ} (hc : 0 ≤ c) (hY : Mom μ p M w Y) : Mom μ p M (c*w) fun x => c * Y x := by
  obtain ⟨h1, h2, h3⟩ := hY
  refine ⟨mul_nonneg hc h1, h2.const_mul c, ?_⟩
  have h4 := eLpNorm_const_smul c Y p μ
  rw [show (fun x => c * Y x) = c • Y from rfl, h4, Real.eNorm_eq_ofReal hc,
    show M*(c*w) = c*(M*w) by ring, ENNReal.ofReal_mul hc]
  gcongr

theorem Mom.sum {ι : Type*} (s : Finset ι) {w : ι → ℝ} {Y : ι → Ω → ℝ} (hp : 1 ≤ p) (hM : 0 ≤ M)
    (h : ∀ i ∈ s, Mom μ p M (w i) (Y i)) : Mom μ p M (∑ i ∈ s, w i) fun x => ∑ i ∈ s, Y i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Mom.zero
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (by simp)).add hp hM (ih fun j hj => h j (by simp [hj]))

theorem Mom.ite (c : Prop) [Decidable c] (hY : c → Mom μ p M w Y) :
    Mom μ p M (if c then w else 0) fun x => if c then Y x else 0 := by
  split_ifs with h
  · exact hY h
  · exact Mom.zero

/-- The norm from the integral of the power. -/
theorem norm_pow (hp : 1 ≤ p) (h0 : ∀ x, 0 ≤ Y x) (hY : AEStronglyMeasurable Y μ)
    (hi : Integrable (fun x => Y x ^ p) μ) :
    eLpNorm Y p μ ^ p = ENNReal.ofReal (∫ x, Y x ^ p ∂μ) := by
  have hp0 : (p:ℝ) ≠ 0 := by positivity
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simp; omega) (by simp) hY, ENNReal.toReal_natCast,
    ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hp0, ENNReal.rpow_one,
    ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun x => pow_nonneg (h0 x) p)]
  refine lintegral_congr fun x => ?_
  rw [Real.eNorm_eq_ofReal (h0 x), ENNReal.rpow_natCast, ENNReal.ofReal_pow (h0 x)]

theorem Mom.of_pow (hp : 1 ≤ p) (h0 : ∀ x, 0 ≤ Y x) (hY : AEStronglyMeasurable Y μ)
    (hi : Integrable (fun x => Y x ^ p) μ) (hM : 1 ≤ M) (h : (∫ x, Y x ^ p ∂μ) ≤ M) :
    Mom μ p M 1 Y := by
  refine ⟨zero_le_one, hY, ?_⟩
  rw [mul_one]
  refine le_of_not_gt fun hlt => ?_
  have h1 := norm_pow hp h0 hY hi
  have h2 : ENNReal.ofReal M ^ p < eLpNorm Y p μ ^ p := ENNReal.pow_lt_pow_left (by omega) hlt
  rw [h1, ← ENNReal.ofReal_pow (by linarith)] at h2
  exact absurd (h2.trans_le (ENNReal.ofReal_le_ofReal h)) (not_lt.mpr (ENNReal.ofReal_le_ofReal
    (le_self_pow₀ hM (by omega))))

theorem Mom.pow (hY : Mom μ p M w Y) (hp : 1 ≤ p) (hM : 0 ≤ M) (h0 : ∀ x, 0 ≤ Y x) :
    Integrable (fun x => Y x ^ p) μ ∧ (∫ x, Y x ^ p ∂μ) ≤ (M*w)^p := by
  obtain ⟨h1, h2, h3⟩ := hY
  have hL : MemLp Y p μ :=
    (memLp_iff_eLpNorm_of_ne_zero (by simp; omega)).mpr (h3.trans_lt ENNReal.ofReal_lt_top)
  have hi : Integrable (fun x => Y x ^ p) μ := by
    have := hL.integrable_norm_pow (by omega)
    refine this.congr (ae_of_all _ fun x => ?_)
    simp only [Real.norm_of_nonneg (h0 x)]
  refine ⟨hi, ?_⟩
  have h4 := pow_le_pow_left h3 p
  rw [norm_pow hp h0 h2 hi, ← ENNReal.ofReal_pow (mul_nonneg hM h1)] at h4
  exact (ENNReal.ofReal_le_ofReal_iff (pow_nonneg (mul_nonneg hM h1) p)).mp h4

end OracleCount.AlmostSure
