module

public import RegularSecond.Maxima.Lower

/-! # Scaling of forms -/

open Matrix
open scoped BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Maxima

variable {κ : Type*} [Fintype κ]

theorem gForm_smul (t : ℝ) (A : Matrix κ κ ℝ) (b w : κ → ℝ) :
    gForm (t • A) (t • b) w = t * gForm A b w := by
  rw [gForm_eq, gForm_eq, smul_mulVec, dotProduct_smul, smul_dotProduct, trace_smul]
  simp only [smul_eq_mul]; ring

theorem gCov_smul (t t' : ℝ) (A A' : Matrix κ κ ℝ) (b b' : κ → ℝ) :
    gCov (t • A) (t • b) (t' • A') (t' • b') = t * t' * gCov A b A' b' := by
  simp only [gCov, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, mul_mul_mul_comm t _ t',
    ← Finset.mul_sum]
  ring

theorem gVar_smul (t : ℝ) (A : Matrix κ κ ℝ) (b : κ → ℝ) :
    gVar (t • A) (t • b) = t ^ 2 * gVar A b := by
  rw [gVar, gCov_smul, gVar, pow_two]

theorem opBound_smul {A : Matrix κ κ ℝ} {q : ℝ} (h : OpBound A q) (t : ℝ) :
    OpBound (t • A) (|t| * q) := by
  refine (opBound_iff _ _).2 ⟨mul_nonneg (abs_nonneg t) h.1, fun w => ?_⟩
  have := mul_le_mul_of_nonneg_left (((opBound_iff _ _).1 h).2 w) (sq_nonneg t)
  rw [smul_mulVec, dotProduct_smul, smul_dotProduct, mul_pow, sq_abs]
  simp only [smul_eq_mul]; linarith

end OracleCount.RegularSecond.Maxima
