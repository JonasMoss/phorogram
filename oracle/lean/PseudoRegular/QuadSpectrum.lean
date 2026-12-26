module

public import PseudoRegular.WindowNear
public import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Tactic

open Matrix Finset
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

variable {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (h : A.IsHermitian)

private theorem quad_eigen_bound {b : ℝ} (hb : ∀ i, ∑ j, |A i j| ≤ b) (i : Fin n) :
    |h.eigenvalues i| ≤ b := by
  let v : Fin n → ℝ := ⇑(h.eigenvectorBasis i)
  obtain ⟨k,_,hk⟩ := exists_max_image univ (fun j => |v j|) ⟨i,mem_univ _⟩
  have hp : 0 < |v k| := by
    by_contra! h0
    apply h.eigenvectorBasis.orthonormal.ne_zero i
    apply PiLp.ext
    intro j
    exact abs_nonpos_iff.mp ((hk j (mem_univ _)).trans h0)
  apply le_of_mul_le_mul_right _ hp
  have hev : A *ᵥ v = h.eigenvalues i • v := h.mulVec_eigenvectorBasis i
  calc
    _ = |(A *ᵥ v) k| := by rw [hev,Pi.smul_apply,smul_eq_mul,abs_mul]
    _ ≤ ∑ j, |A k j * v j| := abs_sum_le_sum_abs (fun j => A k j * v j) univ
    _ ≤ ∑ j, |A k j| * |v k| := sum_le_sum fun j hj => by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hk j hj) (abs_nonneg _)
    _ ≤ _ := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (hb k) hp.le

/-- A finite orthogonal change of variables diagonalizes a centered quadratic
form. The row bound controls every eigenvalue, and the squared coefficients
sum to the squared Hilbert-Schmidt norm. -/
theorem quad_spectrum {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (h : A.IsHermitian)
    {b : ℝ} (hb : ∀ i, ∑ j, |A i j| ≤ b) :
    ∃ (a : Fin n → ℝ) (U : Matrix (Fin n) (Fin n) ℝ),
      U * U.transpose = 1 ∧ (∀ i, |a i| ≤ b) ∧ (∑ i, a i^2) = (∑ i, ∑ j, (A i j)^2) ∧
      ∀ g : Fin n → ℝ, (∑ i, g i * (A.mulVec g) i) - A.trace =
        ∑ i, a i * ((U.mulVec g) i ^ 2 - 1) := by
  let V := (h.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  let a := h.eigenvalues
  have hv : Vᵀ * V = 1 := by
    simpa only [star_eq_conjTranspose,conjTranspose_eq_transpose_of_trivial]
      using Unitary.coe_star_mul_self h.eigenvectorUnitary
  have hd : A = V * diagonal a * Vᵀ := by
    simpa only [Unitary.conjStarAlgAut_apply,star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial,RCLike.ofReal_real_eq_id,Function.id_comp]
      using h.spectral_theorem
  refine ⟨a,Vᵀ,by rw [transpose_transpose,hv],quad_eigen_bound A h hb,?_,?_⟩
  · have hh : A*A = V * diagonal (fun i => a i * a i) * Vᵀ := by
      rw [hd,← diagonal_mul_diagonal]
      simp only [← Matrix.mul_assoc]
      rw [Matrix.mul_assoc _ Vᵀ V,hv,Matrix.mul_one]
    calc
      _ = (A*A).trace := by rw [hh,trace_mul_cycle,hv,Matrix.one_mul,trace_diagonal]; simp [sq]
      _ = _ := by
        simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,sq]
        exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
          rw [show A j i = A i j by simpa using h.apply i j]
  intro g
  change g ⬝ᵥ (A *ᵥ g) - A.trace = _
  rw [hd,trace_mul_cycle,hv,Matrix.one_mul,trace_diagonal,← mulVec_mulVec,← mulVec_mulVec,
    dotProduct_mulVec,← mulVec_transpose]
  simp only [dotProduct,mulVec_diagonal]
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by ring

end OracleCount.PseudoRegular
