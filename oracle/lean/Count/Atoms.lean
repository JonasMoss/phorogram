module

public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Analysis.SpecialFunctions.Stirling
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-! Uniform bounds on Poisson atoms for conditioning on the total count. -/

open MeasureTheory ProbabilityTheory Real Stirling
open scoped NNReal
noncomputable section
@[expose] public section
namespace OracleCount

private theorem atom_stirling {n : ℕ} (hn : 0 < n) :
    √2 * stirlingSeq n * √n * (poissonMeasure (n:ℝ≥0)).real {n} = 1 := by
  rw [poissonMeasure_real_singleton, NNReal.coe_natCast, stirlingSeq,
    sqrt_mul (by positivity), div_pow, exp_neg, ← exp_natCast_mul, mul_one]
  field_simp

private theorem atom_central {n : ℕ} (hn : 0 < n) :
    1 ≤ exp 1 * √n * (poissonMeasure (n:ℝ≥0)).real {n} ∧
    √n * (poissonMeasure (n:ℝ≥0)).real {n} ≤ 1 := by
  have hhi : √2 * stirlingSeq n ≤ exp 1 := by
    have h : stirlingSeq n ≤ stirlingSeq 1 := by
      cases n with
      | zero => omega
      | succ m => exact stirlingSeq'_antitone (Nat.zero_le m)
    refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ √2)).trans ?_
    rw [stirlingSeq_one]
    exact le_of_eq (by field_simp)
  have hlo : 1 ≤ √2 * stirlingSeq n := by
    have h : 1 ≤ √π := by
      rw [← sqrt_one]
      exact sqrt_le_sqrt (by linarith [two_le_pi])
    exact one_le_mul_of_one_le_of_one_le (by rw [← sqrt_one]; exact sqrt_le_sqrt (by norm_num))
      (h.trans (sqrt_pi_le_stirlingSeq hn.ne'))
  constructor
  · refine (atom_stirling hn).ge.trans ?_
    gcongr
  · refine le_trans ?_ (atom_stirling hn).le
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (by positivity) hlo) measureReal_nonneg

/-- For a fixed positive count, the likelihood peaks at its own rate. -/
private theorem atom_peak (r : ℝ≥0) {k : ℕ} (hk : 0 < k) :
    (poissonMeasure r).real {k} ≤ (poissonMeasure (k:ℝ≥0)).real {k} := by
  rw [poissonMeasure_real_singleton, poissonMeasure_real_singleton, NNReal.coe_natCast]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have he : (r:ℝ) ≤ k * exp ((r:ℝ) / k - 1) := by
    rw [← div_le_iff₀' (by positivity : (0:ℝ) < k)]
    linarith [add_one_le_exp ((r:ℝ) / k - 1)]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ r.coe_nonneg he k) (exp_pos _).le).trans ?_
  rw [mul_pow, ← exp_natCast_mul, mul_comm ((k:ℝ)^k), ← mul_assoc, ← exp_add]
  have heq : -(r:ℝ) + k * ((r:ℝ)/k - 1) = -(k:ℝ) := by field_simp; ring
  rw [heq]

private theorem atom_mono (r : ℝ≥0) {j k : ℕ} (hkj : k ≤ j) (hj : (j:ℝ) ≤ r) :
    (poissonMeasure r).real {k} ≤ (poissonMeasure r).real {j} := by
  induction j, hkj using Nat.le_induction with
  | base => exact le_rfl
  | succ m hm ih =>
    refine (ih (le_trans (by norm_cast; omega) hj)).trans ?_
    rw [poissonMeasure_real_singleton, poissonMeasure_real_singleton,
      Nat.factorial_succ, pow_succ, Nat.cast_mul]
    rw [← mul_assoc]
    field_simp
    linarith [mul_le_mul_of_nonneg_left hj (pow_nonneg r.coe_nonneg m)]

private theorem atom_uniform {n : ℕ} (hn : 0 < n) (r : ℝ≥0) (hr : (n:ℝ) / 2 ≤ r)
    (k : ℕ) : √n * (poissonMeasure r).real {k} ≤ 2 := by
  by_cases h : n = 1
  · subst n
    rw [Nat.cast_one, sqrt_one, one_mul]
    exact measureReal_le_one.trans (by norm_num)
  let j := max k (n / 2)
  have hj : 0 < j := by unfold j; omega
  have hm : (poissonMeasure r).real {k} ≤ (poissonMeasure r).real {j} := by
    unfold j
    rcases le_total k (n/2) with hle | hge
    · rw [max_eq_right hle]
      apply atom_mono r hle
      refine le_trans ?_ hr
      rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
      norm_cast
      omega
    · rw [max_eq_left hge]
  have hs : √n ≤ 2 * √j := by
    have hnj : n ≤ 4 * j := by unfold j; omega
    have hnj' : (n:ℝ) ≤ 4 * j := by exact_mod_cast hnj
    refine (sqrt_le_sqrt hnj').trans ?_
    rw [show (4:ℝ) = 2^2 by norm_num, sqrt_mul (by norm_num), sqrt_sq (by norm_num)]
  calc
    _ ≤ 2 * √j * (poissonMeasure (j:ℝ≥0)).real {j} :=
      mul_le_mul hs (hm.trans (atom_peak r hj)) measureReal_nonneg (by positivity)
    _ ≤ 2 := by rw [mul_assoc]; exact mul_le_of_le_one_right (by norm_num) (atom_central hj).2

theorem poisson_atom_bounds : ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, 0 < n →
    1 ≤ C * √n * (poissonMeasure (n:ℝ≥0)).real {n} ∧
    ∀ (r : ℝ≥0), (n:ℝ)/2 ≤ (r:ℝ) → ∀ k : ℕ,
      (poissonMeasure r).real {k} ≤ C * (poissonMeasure (n:ℝ≥0)).real {n} := by
  refine ⟨2 * exp 1, by linarith [add_one_le_exp 1], ?_⟩
  intro n hn
  have hl : 2 ≤ 2 * exp 1 * √n * (poissonMeasure (n:ℝ≥0)).real {n} := by
    linarith [(atom_central hn).1]
  refine ⟨le_trans (by norm_num) hl, ?_⟩
  intro r hr k
  apply le_of_mul_le_mul_left _ (by positivity : 0 < √n)
  refine (atom_uniform hn r hr k).trans (hl.trans ?_)
  exact le_of_eq (by ring)

end OracleCount
