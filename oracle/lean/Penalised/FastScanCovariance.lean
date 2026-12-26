module
public import Penalised.Mean
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Tactic

/-! The two-endpoint covariance kernel of the Brownian scan.
The approximation error is uniform down to the minimum length m. -/

noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.ScanCovariance
open MeasureTheory ProbabilityTheory Real OracleCount.Penalised.Local
open scoped NNReal

def Z (a b : ℝ) (W : Path) := (√(b-a))⁻¹ * (W b - W a)

theorem covariance {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) :
    cov[Z a b, Z c d; wiener] =
      (min b d - min b c - min a d + min a c) / (√(b-a)*√(d-c)) := by
  have hB := wiener_brownian.toIsPreBrownianReal
  have h2 (t : ℝ≥0) := (hB.isGaussianProcess.hasGaussianLaw_eval t).memLp_two
  unfold Z
  erw [covariance_const_mul_left, covariance_const_mul_right,
      covariance_fun_sub_fun_sub (h2 ⟨b,hb⟩) (h2 ⟨a,ha⟩) (h2 ⟨d,hd⟩) (h2 ⟨c,hc⟩),
      hB.covariance_eval, hB.covariance_eval, hB.covariance_eval, hB.covariance_eval]
  change (√(b-a))⁻¹ * ((√(d-c))⁻¹ * (min b d - min b c - min a d + min a c)) = _
  simp only [div_eq_mul_inv, mul_inv]
  ring

theorem overlap {a b c d : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (had : a ≤ d) (hcb : c ≤ b) :
    cov[Z a b, Z c d; wiener] =
      ((b-a)+(d-c)-(|c-a|+|d-b|)) / (2 * (√(b-a)*√(d-c))) := by
  have aux (x y : ℝ) : min x y = (x+y-|y-x|)/2 := by
    rcases le_total x y with h | h
    · rw [min_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]
      ring
    rw [min_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  rw [covariance ha (hc.trans hcb) hc (ha.trans had),
    min_eq_right hcb, min_eq_left had, aux b d, aux a c]
  simp only [div_eq_mul_inv, mul_inv]
  ring

private theorem kernel_error {A B D m : ℝ} (hm : 0 < m) (ha : m ≤ A) (hb : m ≤ B)
    (hd : |A-B| ≤ D) :
    |1 - (A+B-D)/(2 * (√A*√B)) - D/(2*A)| ≤ D^2 / m^2 := by
  have hA := hm.trans_le ha
  have hB := hm.trans_le hb
  let P := √A*√B
  have hp : P^2 = A*B := by rw [show P = √A*√B from rfl, mul_pow, sq_sqrt hA.le, sq_sqrt hB.le]
  have pm : m ≤ P := by
    have := mul_le_mul ha hb hm.le hA.le
    have : 0 ≤ P := by unfold P; positivity
    nlinarith
  have pos := hm.trans_le pm
  have e : |A-P| ≤ D := by
    have hu := abs_le.mp hd
    rcases le_total A B with h|h
    · have h₁ : A ≤ P := by nlinarith
      have h₂ : P ≤ B := by nlinarith
      rw [abs_of_nonpos (by linarith : A-P ≤ 0)]
      linarith
    have h₁ : P ≤ A := by nlinarith
    have h₂ : B ≤ P := by nlinarith
    rw [abs_of_nonneg (by linarith : 0 ≤ A-P)]
    linarith
  have d0 := (abs_nonneg _).trans hd
  change |1 - (A+B-D)/(2*P) - D/(2*A)| ≤ _
  have id : 1 - (A+B-D)/(2*P) - D/(2*A) =
      (D*(A-P) - (A-P)^2)/(2*A*P) := by
    field_simp
    linear_combination hp
  rw [id, abs_div, abs_of_pos (by positivity : 0 < 2*A*P)]
  have bound : |D*(A-P) - (A-P)^2| ≤ 2*D^2 := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_nonneg d0, abs_pow]
    nlinarith [mul_le_mul_of_nonneg_left e d0, pow_le_pow_left₀ (abs_nonneg _) e 2]
  calc
    _ ≤ (2*D^2)/(2*m*m) := div_le_div₀ (by positivity) bound (by positivity)
      (by nlinarith [mul_le_mul ha pm hm.le hA.le])
    _ = _ := by ring

/-- The local structure of the two-parameter field, uniform in the base
point. Moving either endpoint contributes its own absolute displacement. -/
theorem expansion {a b c d m : ℝ} (hm : 0 < m) (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hab : m ≤ b-a) (hcd : m ≤ d-c) (had : a ≤ d) (hcb : c ≤ b) :
    |1 - cov[Z a b, Z c d; wiener] - (|c-a|+|d-b|)/(2*(b-a))| ≤
      (|c-a|+|d-b|)^2 / m^2 := by
  rw [overlap ha hc had hcb]
  apply kernel_error hm hab hcd
  rw [show b-a-(d-c) = (c-a)-(d-b) by ring]
  exact abs_sub _ _

private theorem sep_aux {A B O M : ℝ} (ha : 0 < A) (hb : 0 < B)
    (ho : 0 ≤ O) (oa : O ≤ A) (ob : O ≤ B) (hm : A ≤ M) :
    A - O ≤ 2 * M * (1 - O/(√A*√B)) := by
  let r := O/(√A*√B)
  have h : r^2 ≤ O/A := by
    unfold r
    rw [div_pow, mul_pow, sq_sqrt ha.le, sq_sqrt hb.le]
    field_simp
    nlinarith
  have e : A-O ≤ A*(2*(1-r)) := by
    have hp : O/A ≥ 2*r-1 := by nlinarith [sq_nonneg (r-1)]
    have := (le_div_iff₀ ha).mp hp
    linarith
  have hpos : 0 ≤ 2*(1-r) := nonneg_of_mul_nonneg_right
    ((sub_nonneg.mpr oa).trans e) ha
  exact e.trans ((mul_le_mul_of_nonneg_right hm hpos).trans_eq (by unfold r; ring))

/-- Off-diagonal separation on a bounded-length family. No lower cutoff
is needed, and disjoint intervals have zero covariance. -/
theorem separation {a b c d M : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hab : a < b) (hcd : c < d) (hm : b-a ≤ M) (hn : d-c ≤ M) :
    min 1 ((|c-a|+|d-b|)/(4*M)) ≤ 1 - cov[Z a b, Z c d; wiener] := by
  have hp : 0 < M := by linarith
  by_cases had : a ≤ d
  · by_cases hcb : c ≤ b
    · let O := ((b-a)+(d-c)-(|c-a|+|d-b|))/2
      have ho : 0 ≤ O := by
        unfold O
        rw [abs_eq_max_neg, abs_eq_max_neg]
        simp only [max_def]
        split_ifs <;> linarith
      have oa : O ≤ b-a := by
        unfold O
        linarith [le_abs_self (d-b), neg_le_abs (c-a)]
      have ob : O ≤ d-c := by
        unfold O
        linarith [neg_le_abs (d-b), le_abs_self (c-a)]
      have h₁ := sep_aux (sub_pos.mpr hab) (sub_pos.mpr hcd) ho oa ob hm
      have h₂ := sep_aux (sub_pos.mpr hcd) (sub_pos.mpr hab) ho ob oa hn
      rw [mul_comm (√(d-c))] at h₂
      rw [overlap ha hc had hcb, div_mul_eq_div_div _ 2 _]
      refine (min_le_right _ _).trans ((div_le_iff₀ (by positivity)).mpr ?_)
      unfold O at *
      linarith
    rw [covariance ha (by linarith) hc (by linarith), min_eq_left (by linarith : b ≤ d),
      min_eq_left (by linarith : b ≤ c), min_eq_left had, min_eq_left (by linarith : a ≤ c)]
    simp
  rw [covariance ha (by linarith) hc (by linarith), min_eq_right (by linarith : d ≤ b),
    min_eq_right (by linarith : c ≤ b), min_eq_right (by linarith : d ≤ a),
    min_eq_right (by linarith : c ≤ a)]
  rw [show d-c-d+c = 0 by ring, zero_div, sub_zero]
  exact
    min_le_left (1:ℝ) ((|c-a|+|d-b|)/(4*M))

end OracleCount.Penalised.Extreme.Fast.ScanCovariance
