module

public import RegularSecond.Noise.Center

/-! # Projecting out one direction

The counts sum to n, so their Gaussian version is a normal vector with its component along
$u=(\sqrt{\pi_i})$ removed. This changes covariances by terms of rank one only. -/

open MeasureTheory Set Filter Real Matrix
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Noise

variable {κ : Type*} [Fintype κ] {u : κ → ℝ} {A A' : Matrix κ κ ℝ} {b b' : κ → ℝ}

/-- w without its component along u. -/
def projV (u w : κ → ℝ) : κ → ℝ := w - (u ⬝ᵥ w) • u
/-- PAP for the projection P. -/
def projA (u : κ → ℝ) (A : Matrix κ κ ℝ) : Matrix κ κ ℝ :=
  A - vecMulVec u (A *ᵥ u) - vecMulVec (A *ᵥ u) u + (u ⬝ᵥ A *ᵥ u) • vecMulVec u u

theorem projV_dot (b w : κ → ℝ) : projV u b ⬝ᵥ w = b ⬝ᵥ projV u w := by
  simp only [projV, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    dotProduct_comm b u]; ring

theorem symm_dot (hA : A.IsSymm) (v w : κ → ℝ) : v ⬝ᵥ A *ᵥ w = A *ᵥ v ⬝ᵥ w := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hA.eq]

theorem projA_mulVec (hA : A.IsSymm) (w : κ → ℝ) :
    projA u A *ᵥ w = projV u (A *ᵥ projV u w) := by
  have h : A *ᵥ u ⬝ᵥ w = u ⬝ᵥ A *ᵥ w := (symm_dot hA u w).symm
  simp only [projA, projV, add_mulVec, sub_mulVec, smul_mulVec, vecMulVec_mulVec, mulVec_sub,
    mulVec_smul, dotProduct_sub, dotProduct_smul, h]
  ext k
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, MulOpposite.smul_eq_mul_unop,
    MulOpposite.unop_op]
  ring

omit [Fintype κ] in
theorem isSymm_vec (x y : κ → ℝ) : (vecMulVec x y)ᵀ = vecMulVec y x := by
  ext i j; simp [vecMulVec_apply, mul_comm]

theorem projA_symm (hA : A.IsSymm) : (projA u A).IsSymm := by
  rw [Matrix.IsSymm, projA, transpose_add, transpose_sub, transpose_sub, transpose_smul,
    isSymm_vec, isSymm_vec, isSymm_vec, hA.eq]
  abel

theorem gForm_proj (hu : u ⬝ᵥ u = 1) (hA : A.IsSymm) (b w : κ → ℝ) :
    gForm (projA u A) (projV u b) w = projV u w ⬝ᵥ A *ᵥ projV u w -
      (A.trace - u ⬝ᵥ A *ᵥ u) + b ⬝ᵥ projV u w := by
  rw [Maxima.gForm_eq, projA_mulVec hA, projV_dot, ← projV_dot w]
  congr 2
  simp only [projA, trace_add, trace_sub, trace_smul, trace_vecMulVec, hu, smul_eq_mul,
    dotProduct_comm (A *ᵥ u) u]
  ring

theorem projV_sq (hu : u ⬝ᵥ u = 1) (w : κ → ℝ) :
    projV u w ⬝ᵥ projV u w = w ⬝ᵥ w - (u ⬝ᵥ w) ^ 2 := by
  simp only [projV, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    dotProduct_comm w u, hu]; ring

theorem projA_op (hu : u ⬝ᵥ u = 1) (hA : A.IsSymm) {q : ℝ} (hq : OpBound A q) :
    OpBound (projA u A) q := by
  obtain ⟨h0, h⟩ := (Maxima.opBound_iff A q).1 hq
  refine (Maxima.opBound_iff _ _).2 ⟨h0, fun w => ?_⟩
  rw [projA_mulVec hA, projV_sq hu]
  have h1 := h (projV u w)
  rw [projV_sq hu w] at h1
  nlinarith [sq_nonneg (u ⬝ᵥ A *ᵥ projV u w), mul_nonneg (sq_nonneg q) (sq_nonneg (u ⬝ᵥ w))]

/-- $\sum_{jk}A_{jk}B_{jk}$ -/
def fro (A B : Matrix κ κ ℝ) : ℝ := ∑ j, ∑ k, A j k * B j k

theorem fro_add (A B C : Matrix κ κ ℝ) : fro (A + B) C = fro A C + fro B C := by
  simp only [fro, Matrix.add_apply, add_mul, Finset.sum_add_distrib]
theorem fro_sub (A B C : Matrix κ κ ℝ) : fro (A - B) C = fro A C - fro B C := by
  simp only [fro, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]
theorem fro_smul (t : ℝ) (A C : Matrix κ κ ℝ) : fro (t • A) C = t * fro A C := by
  simp only [fro, Matrix.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
theorem fro_comm (A B : Matrix κ κ ℝ) : fro A B = fro B A := by simp only [fro, mul_comm]
theorem fro_vec (x y : κ → ℝ) (B : Matrix κ κ ℝ) : fro (vecMulVec x y) B = x ⬝ᵥ B *ᵥ y := by
  simp only [fro, vecMulVec_apply, dotProduct, mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem gCov_fro (A A' : Matrix κ κ ℝ) (b b' : κ → ℝ) : gCov A b A' b' = 2 * fro A A' + b ⬝ᵥ b' := rfl

theorem fro_proj (hu : u ⬝ᵥ u = 1) (hA : A.IsSymm) (hA' : A'.IsSymm) :
    fro (projA u A) (projA u A') = fro A A' - 2 * (A *ᵥ u ⬝ᵥ A' *ᵥ u) +
      (u ⬝ᵥ A *ᵥ u) * (u ⬝ᵥ A' *ᵥ u) := by
  have hp : projV u u = 0 := by rw [projV, hu, one_smul, sub_self]
  have hP : projA u A' *ᵥ u = 0 := by
    rw [projA_mulVec hA', hp, mulVec_zero, projV, dotProduct_zero, zero_smul, sub_zero]
  have h1 : fro (projA u A) (projA u A') = fro (projA u A') A := by
    conv_lhs => rw [projA, fro_add, fro_sub, fro_sub, fro_smul, fro_vec, fro_vec, fro_vec, hP]
    rw [symm_dot (projA_symm hA'), hP, fro_comm]
    simp
  rw [h1, projA, fro_add, fro_sub, fro_sub, fro_smul, fro_vec, fro_vec, fro_vec, fro_comm,
    symm_dot hA u (A' *ᵥ u), dotProduct_comm (A' *ᵥ u) (A *ᵥ u)]
  ring

/-- **Covariances after the projection.** -/
theorem gCov_proj (hu : u ⬝ᵥ u = 1) (hA : A.IsSymm) (hA' : A'.IsSymm) :
    gCov (projA u A) (projV u b) (projA u A') (projV u b') = gCov A b A' b' -
      4 * (A *ᵥ u ⬝ᵥ A' *ᵥ u) + 2 * ((u ⬝ᵥ A *ᵥ u) * (u ⬝ᵥ A' *ᵥ u)) - (u ⬝ᵥ b) * (u ⬝ᵥ b') := by
  have h : projV u b ⬝ᵥ projV u b' = b ⬝ᵥ b' - (u ⬝ᵥ b) * (u ⬝ᵥ b') := by
    simp only [projV, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, dotProduct_comm b u, hu]; ring
  rw [gCov_fro, gCov_fro, fro_proj hu hA hA', h]; ring

theorem gCov_proj_close (hu : u ⬝ᵥ u = 1) (hA : A.IsSymm) (hA' : A'.IsSymm) {q e : ℝ}
    (hq : OpBound A q) (hq' : OpBound A' q) (h1 : |u ⬝ᵥ b| ≤ e) (h2 : |u ⬝ᵥ b'| ≤ e) :
    |gCov (projA u A) (projV u b) (projA u A') (projV u b') - gCov A b A' b'| ≤
      6 * q ^ 2 + e ^ 2 := by
  have n1 : Maxima.nrm u = 1 := by
    have := Maxima.nrm_sq u
    rw [hu] at this
    nlinarith [Maxima.nrm_nonneg u]
  have dot (x y : κ → ℝ) : |x ⬝ᵥ y| ≤ Maxima.nrm x * Maxima.nrm y := by
    have a := Maxima.dot_le (-x) y
    have : Maxima.nrm (-x) = Maxima.nrm x := by simp [Maxima.nrm]
    rw [neg_dotProduct, this] at a
    exact abs_le.mpr ⟨by linarith, Maxima.dot_le x y⟩
  have m1 := Maxima.nrm_mulVec hq u
  have m2 := Maxima.nrm_mulVec hq' u
  rw [n1, mul_one] at m1 m2
  have a0 := Maxima.nrm_nonneg (A *ᵥ u)
  have a0' := Maxima.nrm_nonneg (A' *ᵥ u)
  have a1 : |A *ᵥ u ⬝ᵥ A' *ᵥ u| ≤ q * q :=
    (dot _ _).trans (mul_le_mul m1 m2 a0' hq.1)
  have a2 : |u ⬝ᵥ A *ᵥ u| ≤ q := (dot _ _).trans (by rw [n1, one_mul]; exact m1)
  have a3 : |u ⬝ᵥ A' *ᵥ u| ≤ q := (dot _ _).trans (by rw [n1, one_mul]; exact m2)
  have a4 : |(u ⬝ᵥ A *ᵥ u) * (u ⬝ᵥ A' *ᵥ u)| ≤ q * q := by
    rw [abs_mul]; exact mul_le_mul a2 a3 (abs_nonneg _) hq.1
  have a5 : |(u ⬝ᵥ b) * (u ⬝ᵥ b')| ≤ e * e := by
    rw [abs_mul]; exact mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)
  rw [gCov_proj hu hA hA']
  rw [abs_le] at a1 a4 a5 ⊢
  constructor <;> nlinarith

end OracleCount.RegularSecond.Noise
