module

public import RegularSecond.Maxima.Mgf1

/-! # The moment generating function of a form

An orthogonal change of variables turns the form into a sum of independent terms. -/

open MeasureTheory ProbabilityTheory Real Set Matrix
open scoped BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Maxima

variable {κ : Type*} [Fintype κ]

theorem gForm_eq (A : Matrix κ κ ℝ) (b w : κ → ℝ) :
    gForm A b w = w ⬝ᵥ A *ᵥ w - A.trace + b ⬝ᵥ w := by
  simp only [gForm, dotProduct, mulVec, trace, diag_apply, Finset.mul_sum]
  congr 2
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring

theorem gVar_eq {A : Matrix κ κ ℝ} (hA : A.IsSymm) (b : κ → ℝ) :
    gVar A b = 2 * (A * A).trace + b ⬝ᵥ b := by
  simp only [gVar, gCov, dotProduct, trace, diag_apply]
  congr 2
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  change A j k * A j k = A j k * A k j
  rw [hA.apply j k]

theorem opBound_iff (A : Matrix κ κ ℝ) (q : ℝ) :
    OpBound A q ↔ 0 ≤ q ∧ ∀ w, A *ᵥ w ⬝ᵥ A *ᵥ w ≤ q ^ 2 * (w ⬝ᵥ w) := by
  simp only [OpBound, dotProduct, mulVec, pow_two]

/-- Normal vectors are rotation invariant, in the basis that diagonalizes A. -/
theorem exists_diag [DecidableEq κ] {A : Matrix κ κ ℝ} (hA : A.IsSymm) :
    ∃ (U : Matrix κ κ ℝ) (l : κ → ℝ), Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧ Uᵀ * A * U = Matrix.diagonal l ∧
      MeasurePreserving (fun g => U *ᵥ g) (normalLaw κ) (normalLaw κ) := by
  have h : A.IsHermitian := by rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]; exact hA
  set U : Matrix κ κ ℝ := (h.eigenvectorUnitary : Matrix κ κ ℝ) with hU
  have hs : star U = Uᵀ := by rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
  have h1 : Uᵀ * U = 1 := by rw [← hs]; exact Unitary.coe_star_mul_self h.eigenvectorUnitary
  have h2 : U * Uᵀ = 1 := by rw [← hs]; exact Unitary.coe_mul_star_self h.eigenvectorUnitary
  refine ⟨U, h.eigenvalues, h1, h2, ?_, ?_⟩
  · have := h.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply, ← hU] at this
    conv_lhs => rw [this]
    change Uᵀ * (U * Matrix.diagonal _ * star U) * U = _
    rw [hs, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h1, Matrix.one_mul, Matrix.mul_assoc, h1,
      Matrix.mul_one]
    rfl
  · have hm : Measurable fun g : κ → ℝ => U *ᵥ g :=
      (Continuous.matrix_mulVec continuous_const continuous_id).measurable
    refine ⟨hm, ?_⟩
    have e := stdGaussian_eq_map_pi_orthonormalBasis h.eigenvectorBasis
    rw [← map_pi_eq_stdGaussian] at e
    have e2 := congrArg (Measure.map (WithLp.ofLp (p := 2))) e
    rw [Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)]
      at e2
    have e3 : (WithLp.ofLp (p := 2)) ∘ (WithLp.toLp 2) = (id : (κ → ℝ) → κ → ℝ) := rfl
    rw [e3, Measure.map_id] at e2
    rw [normalLaw]
    conv_rhs => rw [e2]
    congr 1
    ext g j
    simp [mulVec, dotProduct, hU, mul_comm]

theorem gForm_diag [DecidableEq κ] {A U : Matrix κ κ ℝ} {l : κ → ℝ} (h2 : U * Uᵀ = 1)
    (hD : Uᵀ * A * U = Matrix.diagonal l) (b g : κ → ℝ) :
    gForm A b (U *ᵥ g) = ∑ k, (l k * (g k ^ 2 - 1) + (Uᵀ *ᵥ b) k * g k) := by
  have ht : A.trace = ∑ k, l k := by
    rw [← trace_diagonal, ← hD, Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc, h2,
      Matrix.mul_one]
  have hq : U *ᵥ g ⬝ᵥ A *ᵥ (U *ᵥ g) = g ⬝ᵥ Matrix.diagonal l *ᵥ g := by
    rw [← hD, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec g, vecMul_transpose]
  have hb : b ⬝ᵥ U *ᵥ g = Uᵀ *ᵥ b ⬝ᵥ g := by
    rw [dotProduct_mulVec, ← vecMul_transpose Uᵀ, transpose_transpose]
  rw [gForm_eq, ht, hq, hb]
  simp only [dotProduct, mulVec_diagonal, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => by ring

theorem gVar_diag [DecidableEq κ] {A U : Matrix κ κ ℝ} {l : κ → ℝ} (hA : A.IsSymm)
    (h2 : U * Uᵀ = 1) (hD : Uᵀ * A * U = Matrix.diagonal l) (b : κ → ℝ) :
    gVar A b = ∑ k, (2 * l k ^ 2 + (Uᵀ *ᵥ b) k ^ 2) := by
  have ht : (A * A).trace = ∑ k, l k ^ 2 := by
    have : ∑ k, l k ^ 2 = (Matrix.diagonal l * Matrix.diagonal l).trace := by
      simp [diagonal_mul_diagonal, trace_diagonal, pow_two]
    rw [this, ← hD, show Uᵀ * A * U * (Uᵀ * A * U) = Uᵀ * (A * (U * Uᵀ) * A * U) by
      simp only [Matrix.mul_assoc], trace_mul_comm, h2, Matrix.mul_one,
      trace_mul_comm Uᵀ, Matrix.mul_assoc (A * A), h2, Matrix.mul_one]
  have hb : Uᵀ *ᵥ b ⬝ᵥ Uᵀ *ᵥ b = b ⬝ᵥ b := by
    rw [dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, h2, one_mulVec]
  rw [gVar_eq hA, ht, ← hb]
  simp [dotProduct, Finset.sum_add_distrib, Finset.mul_sum, pow_two]

theorem diag_le [DecidableEq κ] {A U : Matrix κ κ ℝ} {l : κ → ℝ} {q : ℝ} (hA : OpBound A q)
    (h1 : Uᵀ * U = 1) (h2 : U * Uᵀ = 1) (hD : Uᵀ * A * U = Matrix.diagonal l) (k : κ) : |l k| ≤ q := by
  rw [opBound_iff] at hA
  have h := hA.2 (U *ᵥ Pi.single k 1)
  have e1 : A *ᵥ (U *ᵥ Pi.single k 1) = U *ᵥ (l k • Pi.single k 1) := by
    have : A * U = U * Matrix.diagonal l := by
      rw [← hD, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h2, Matrix.one_mul]
    rw [mulVec_mulVec, this, ← mulVec_mulVec]
    congr 1
    ext i
    by_cases hi : i = k <;> simp [mulVec_diagonal, hi]
  have e2 (x : κ → ℝ) : U *ᵥ x ⬝ᵥ U *ᵥ x = x ⬝ᵥ x := by
    rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, h1, one_mulVec]
  rw [e1, e2, e2] at h
  simp at h
  exact abs_le_of_sq_le_sq (by nlinarith) hA.1

/-- Two-sided bounds for the moment generating function, with integrability. -/
theorem mgf_form {A : Matrix κ κ ℝ} (hA : A.IsSymm) {q : ℝ} (hq : OpBound A q) (b : κ → ℝ)
    {θ : ℝ} (h0 : 0 ≤ θ) (hθ : θ * q ≤ 1/8) :
    exp (θ ^ 2 / 2 * gVar A b * (1 - 8 * (θ * q))) ≤
        ∫ w, exp (θ * gForm A b w) ∂normalLaw κ ∧
      ∫ w, exp (θ * gForm A b w) ∂normalLaw κ ≤
        exp (θ ^ 2 / 2 * gVar A b * (1 + 8 * (θ * q))) := by
  classical
  obtain ⟨U, l, h1, h2, hD, hm⟩ := exists_diag hA
  have hc : Continuous fun w => exp (θ * gForm A b w) := by unfold gForm; fun_prop
  have e : ∫ w, exp (θ * gForm A b w) ∂normalLaw κ =
      ∏ k, ∫ x, exp (θ * l k * (x ^ 2 - 1) + θ * (Uᵀ *ᵥ b) k * x) ∂gaussianReal 0 1 := by
    conv_lhs => rw [← hm.map_eq]
    rw [integral_map hm.aemeasurable hc.aestronglyMeasurable, normalLaw,
      ← integral_fintype_prod_eq_prod]
    refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
    simp only
    rw [gForm_diag h2 hD, ← exp_sum, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => by ring
  have hu (k : κ) : |θ * l k| ≤ θ * q := by
    rw [abs_mul, abs_of_nonneg h0]
    exact mul_le_mul_of_nonneg_left (diag_le hq h1 h2 hD k) h0
  rw [e, gVar_diag hA h2 hD, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, exp_sum, exp_sum]
  have hs (k : κ) : θ ^ 2 / 2 * (2 * l k ^ 2 + (Uᵀ *ᵥ b) k ^ 2) =
      (θ * l k) ^ 2 + (θ * (Uᵀ *ᵥ b) k) ^ 2 / 2 := by ring
  constructor
  · refine Finset.prod_le_prod₀ (fun k _ => (exp_pos _).le) fun k _ => ?_
    refine le_trans (exp_le_exp.2 ?_) (mgf1_bounds ((hu k).trans hθ)).1
    rw [hs]
    exact mul_le_mul_of_nonneg_left (by linarith [hu k]) (by positivity)
  · refine Finset.prod_le_prod₀ (fun k _ => integral_nonneg fun _ => (exp_pos _).le) fun k _ => ?_
    refine (mgf1_bounds ((hu k).trans hθ)).2.trans (exp_le_exp.2 ?_)
    rw [hs]
    exact mul_le_mul_of_nonneg_left (by linarith [hu k]) (by positivity)

theorem mgf_form_integrable {A : Matrix κ κ ℝ} (hA : A.IsSymm) {q : ℝ} (hq : OpBound A q)
    (b : κ → ℝ) {θ : ℝ} (h0 : 0 ≤ θ) (hθ : θ * q ≤ 1/8) :
    Integrable (fun w => exp (θ * gForm A b w)) (normalLaw κ) := by
  by_contra h
  have := (mgf_form hA hq b h0 hθ).1
  rw [integral_undef h] at this
  exact absurd this (not_le.2 (exp_pos _))

end OracleCount.RegularSecond.Maxima
