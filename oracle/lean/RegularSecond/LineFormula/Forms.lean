module

public import RegularSecond.LineFormula.Couple
public import RegularSecond.Noise.Proj

/-! # Weighted squares of counts on disjoint intervals, and their Gaussian version

For intervals I_j=(l_j,r_j] and weights c_j the statistic is $\sum_jc_j[(N_j-\lambda_j)^2-
\lambda_j(1-p_j)]$. Its Gaussian version is a quadratic form with operator norm at most
max n c_j p_j, and covariances $2n^2\sum_{ij}c_ic'_jP(I_i\cap I'_j)^2$ up to a term of rank one. -/

open MeasureTheory ProbabilityTheory Set Filter Real Matrix
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.LineFormula
open Noise

/-- Finitely many intervals with weights. -/
structure Fam where
  J : Finset ℤ
  l : ℤ → ℝ
  r : ℤ → ℝ
  c : ℤ → ℝ

namespace Fam
variable (F : Fam)

def ivl (j : ℤ) : Set ℝ := Ioc (F.l j) (F.r j)

/-- Disjoint intervals with ends in P and nonnegative weights. -/
structure Good (P : Finset ℝ) : Prop where
  le : ∀ j ∈ F.J, F.l j ≤ F.r j
  left : ∀ j ∈ F.J, F.l j ∈ P
  right : ∀ j ∈ F.J, F.r j ∈ P
  disj : ∀ i ∈ F.J, ∀ j ∈ F.J, i ≠ j → Disjoint (F.ivl i) (F.ivl j)
  nonneg : ∀ j ∈ F.J, 0 ≤ F.c j

/-- The statistic, as a function of the centred counts. -/
def stat (ν : Measure ℝ) (n : ℕ) (y : ℤ → ℝ) : ℝ :=
  ∑ j ∈ F.J, F.c j * (y j ^ 2 - n * ν.real (F.ivl j) * (1 - ν.real (F.ivl j)))

/-- The increments of a sequence of partial sums. -/
def inc {P : Finset ℝ} (z : P → ℝ) (j : ℤ) : ℝ :=
  (if h : F.r j ∈ P then z ⟨F.r j, h⟩ else 0) - if h : F.l j ∈ P then z ⟨F.l j, h⟩ else 0

/-- $2n^2\sum_{ij}c_ic'_jP(I_i\cap I'_j)^2$ -/
def cov (ν : Measure ℝ) (n : ℕ) (F' : Fam) : ℝ :=
  2 * n ^ 2 * ∑ i ∈ F.J, ∑ j ∈ F'.J, F.c i * F'.c j * ν.real (F.ivl i ∩ F'.ivl j) ^ 2

end Fam

variable (ν : Measure ℝ) (P : Finset ℝ)

/-- s is one of the cut points in k. -/
def On (k : Finset P) (s : ℝ) : Prop := ∃ h : s ∈ P, (⟨s, h⟩ : P) ∈ k

theorem on_atom {s : ℝ} (hs : s ∈ P) (x : ℝ) : On P (atom P x) s ↔ x ≤ s := by
  simp [On, atom, hs]

open Classical in
/-- The vector of an interval, and the one of the whole line. -/
def vec (l r : ℝ) (k : Finset P) : ℝ := √(aw ν P k) * if On P k r ∧ ¬ On P k l then 1 else 0

def one (k : Finset P) : ℝ := √(aw ν P k)

variable [IsProbabilityMeasure ν]

theorem one_dot : one ν P ⬝ᵥ one ν P = 1 := by
  simp only [dotProduct, one, mul_self_sqrt (aw_nonneg ν P _), aw_sum]

theorem mem_ivl {l r : ℝ} (hl : l ∈ P) (hr : r ∈ P) (x : ℝ) :
    x ∈ Ioc l r ↔ On P (atom P x) r ∧ ¬ On P (atom P x) l := by
  rw [on_atom P hl, on_atom P hr, mem_Ioc, not_le, and_comm]

theorem vec_dot {l r l' r' : ℝ} (hl : l ∈ P) (hr : r ∈ P) (hl' : l' ∈ P) (hr' : r' ∈ P) :
    vec ν P l r ⬝ᵥ vec ν P l' r' = ν.real (Ioc l r ∩ Ioc l' r') := by
  classical
  rw [← atom_sum ν P (fun k => (On P k r ∧ ¬ On P k l) ∧ On P k r' ∧ ¬ On P k l') (fun x => by
    rw [mem_inter_iff, mem_ivl P hl hr, mem_ivl P hl' hr'])]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h := mul_self_sqrt (aw_nonneg ν P k)
  simp only [vec]
  by_cases h1 : On P k r ∧ ¬ On P k l <;> by_cases h2 : On P k r' ∧ ¬ On P k l' <;> simp [h1, h2, h]

theorem vec_one {l r : ℝ} (hl : l ∈ P) (hr : r ∈ P) :
    vec ν P l r ⬝ᵥ one ν P = ν.real (Ioc l r) := by
  classical
  rw [← atom_sum ν P (fun k => On P k r ∧ ¬ On P k l) (fun x => mem_ivl P hl hr x)]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h := mul_self_sqrt (aw_nonneg ν P k)
  simp only [vec, one]
  by_cases h1 : On P k r ∧ ¬ On P k l <;> simp [h1, h]

/-- The increments of the Gaussian partial sums. -/
theorem gcd_inc (n : ℕ) {l r : ℝ} (hlr : l ≤ r) (hl : l ∈ P) (hr : r ∈ P) (w : Finset P → ℝ) :
    gcd' ν P n w ⟨r, hr⟩ - gcd' ν P n w ⟨l, hl⟩ = √n * (vec ν P l r ⬝ᵥ projV (one ν P) w) := by
  classical
  have hp : ν.real (Ioc l r) = cd ν r - cd ν l := by
    have h1 : Iic r = Iic l ∪ Ioc l r := (Iic_union_Ioc_eq_Iic hlr).symm
    have h2 : Disjoint (Iic l) (Ioc l r) := Set.disjoint_left.mpr fun x hx hx' =>
      absurd hx'.1 (not_lt.mpr hx)
    have h3 := measureReal_union (μ := ν) h2 measurableSet_Ioc
    rw [← h1] at h3
    rw [cd, cd, h3]; ring
  rw [projV, dotProduct_sub, dotProduct_smul, vec_one ν P hl hr, hp, smul_eq_mul, gcd', gcd',
    ← Finset.sum_sub_distrib]
  simp only [dotProduct]
  rw [Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have key : √(aw ν P k) * ((if (⟨r, hr⟩ : P) ∈ k then (1:ℝ) else 0) -
      if (⟨l, hl⟩ : P) ∈ k then 1 else 0) = vec ν P l r k := by
    have e1 : On P k r ↔ (⟨r, hr⟩ : P) ∈ k := by simp [On, hr]
    have e2 : On P k l ↔ (⟨l, hl⟩ : P) ∈ k := by simp [On, hl]
    simp only [vec, e1, e2]
    by_cases h1 : (⟨r, hr⟩ : P) ∈ k <;> by_cases h2 : (⟨l, hl⟩ : P) ∈ k <;> simp [h1, h2]
    by_contra h3
    have h4 : aw ν P k ≠ 0 := fun h => h3 (by rw [h, sqrt_zero])
    have h5 : (atom P ⁻¹' {k}).Nonempty := by
      by_contra h; exact h4 (by rw [aw, not_nonempty_iff_eq_empty.mp h, measureReal_empty])
    obtain ⟨x, hx⟩ := h5
    rw [← mem_singleton_iff.mp hx, mem_atom] at h1 h2
    exact h1 (le_trans h2 hlr)
  rw [← key]; simp only [one]; ring

namespace Fam
variable (F F' : Fam) (n : ℕ)

/-- The matrix before the projection. -/
def mat : Matrix (Finset P) (Finset P) ℝ :=
  ∑ j ∈ F.J, (n * F.c j) • vecMulVec (vec ν P (F.l j) (F.r j)) (vec ν P (F.l j) (F.r j))

/-- The matrix of the Gaussian version. -/
def gA : Matrix (Finset P) (Finset P) ℝ := projA (one ν P) (F.mat ν P n)

omit [IsProbabilityMeasure ν] in
theorem mat_symm : (F.mat ν P n).IsSymm := by
  rw [Matrix.IsSymm, mat, transpose_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [transpose_smul, isSymm_vec]

omit [IsProbabilityMeasure ν] in
theorem gA_symm : (F.gA ν P n).IsSymm := projA_symm (F.mat_symm ν P n)

omit [IsProbabilityMeasure ν] in
theorem mat_mulVec (w : Finset P → ℝ) : F.mat ν P n *ᵥ w =
    ∑ j ∈ F.J, (n * F.c j * (vec ν P (F.l j) (F.r j) ⬝ᵥ w)) • vec ν P (F.l j) (F.r j) := by
  rw [mat, sum_mulVec]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_mulVec, vecMulVec_mulVec]
  ext k; simp; ring

omit [IsProbabilityMeasure ν] in
theorem mat_form (x y : Finset P → ℝ) : x ⬝ᵥ F.mat ν P n *ᵥ y = ∑ j ∈ F.J,
    n * F.c j * ((vec ν P (F.l j) (F.r j) ⬝ᵥ x) * (vec ν P (F.l j) (F.r j) ⬝ᵥ y)) := by
  rw [mat_mulVec, dotProduct_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [dotProduct_smul, smul_eq_mul, dotProduct_comm x]; ring

variable {F F' P}

theorem mat_trace (hF : F.Good P) :
    (F.mat ν P n).trace = ∑ j ∈ F.J, n * F.c j * ν.real (F.ivl j) := by
  rw [mat, trace_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [trace_smul, trace_vecMulVec, vec_dot ν P (hF.left j hj) (hF.right j hj) (hF.left j hj)
    (hF.right j hj), inter_self, smul_eq_mul]; rfl

/-- **The Gaussian version is a quadratic form.** -/
theorem gForm_gA (hF : F.Good P) (w : Finset P → ℝ) :
    gForm (F.gA ν P n) 0 w = F.stat ν n (F.inc (gcd' ν P n w)) := by
  have h := gForm_proj (one_dot ν P) (F.mat_symm ν P n) 0 w
  have h0 : projV (one ν P) (0 : Finset P → ℝ) = 0 := by simp [projV]
  rw [h0, zero_dotProduct, add_zero] at h
  rw [gA, h, mat_form, mat_form, mat_trace ν n hF, stat, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [vec_one ν P (hF.left j hj) (hF.right j hj), inc, dite_eq_left (hF.right j hj),
    dite_eq_left (hF.left j hj), gcd_inc ν P n (hF.le j hj) (hF.left j hj) (hF.right j hj), mul_pow,
    sq_sqrt n.cast_nonneg]
  simp only [ivl]; ring

theorem mat_op (hF : F.Good P) {q : ℝ} (hq0 : 0 ≤ q)
    (hq : ∀ j ∈ F.J, n * F.c j * ν.real (F.ivl j) ≤ q) : OpBound (F.mat ν P n) q := by
  classical
  refine (Maxima.opBound_iff _ _).2 ⟨hq0, fun w => ?_⟩
  let v (j : ℤ) := vec ν P (F.l j) (F.r j)
  have vd {i j} (hi : i ∈ F.J) (hj : j ∈ F.J) : v i ⬝ᵥ v j = ν.real (F.ivl i ∩ F.ivl j) :=
    vec_dot ν P (hF.left i hi) (hF.right i hi) (hF.left j hj) (hF.right j hj)
  have e1 : F.mat ν P n *ᵥ w ⬝ᵥ F.mat ν P n *ᵥ w =
      ∑ j ∈ F.J, (n * F.c j * (v j ⬝ᵥ w)) ^ 2 * ν.real (F.ivl j) := by
    conv_lhs => rw [mat_mulVec]
    rw [sum_dotProduct]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [dotProduct_sum, Finset.sum_eq_single_of_mem i hi fun j hj hji => ?_]
    · rw [smul_dotProduct, dotProduct_smul, vd hi hi, inter_self]; simp only [smul_eq_mul, v]; ring
    · rw [smul_dotProduct, dotProduct_smul, vd hi hj,
        (hF.disj i hi j hj hji.symm).inter_eq, measureReal_empty]; simp
  -- Bessel's inequality for the disjoint vectors
  have e2 : ∑ j ∈ F.J, n * F.c j * (v j ⬝ᵥ w) ^ 2 ≤ q * (w ⬝ᵥ w) := by
    let vk (j : ℤ) (k : Finset P) : ℝ := if v j k = 0 then 0 else w k
    have h1 (j) (hj : j ∈ F.J) : (v j ⬝ᵥ w) ^ 2 ≤ ν.real (F.ivl j) * (vk j ⬝ᵥ vk j) := by
      have e : v j ⬝ᵥ w = v j ⬝ᵥ vk j := by
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases h : v j k = 0 <;> simp [vk, h]
      have h2 := vd hj hj
      rw [inter_self] at h2
      rw [e, ← h2]
      simp only [dotProduct]
      have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (v j) (vk j)
      simpa only [sq] using this
    have h3 : ∑ j ∈ F.J, vk j ⬝ᵥ vk j ≤ w ⬝ᵥ w := by
      simp only [dotProduct]
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun k _ => ?_
      by_cases h : ∃ j ∈ F.J, v j k ≠ 0
      · obtain ⟨j, hj, hjk⟩ := h
        rw [Finset.sum_eq_single_of_mem j hj fun i hi hij => ?_]
        · simp [vk, hjk]
        · have h4 := vd hi hj
          rw [(hF.disj i hi j hj hij).inter_eq, measureReal_empty] at h4
          have hnn (j k) : 0 ≤ v j k := by
            simp only [v, vec]; positivity
          have h5 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => mul_nonneg (hnn i k) (hnn j k)).mp
            h4 k (Finset.mem_univ k)
          have h6 : v i k = 0 := (mul_eq_zero.mp h5).resolve_right hjk
          simp [vk, h6]
      · push Not at h
        rw [Finset.sum_eq_zero (s := F.J) (f := fun j => vk j k * vk j k)
          fun j hj => by simp [vk, h j hj]]
        exact mul_self_nonneg _
    calc _ ≤ ∑ j ∈ F.J, q * (vk j ⬝ᵥ vk j) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have h4 : 0 ≤ n * F.c j := mul_nonneg n.cast_nonneg (hF.nonneg j hj)
          have h5 : 0 ≤ vk j ⬝ᵥ vk j := Finset.sum_nonneg fun k _ => mul_self_nonneg _
          calc _ ≤ n * F.c j * (ν.real (F.ivl j) * (vk j ⬝ᵥ vk j)) :=
                mul_le_mul_of_nonneg_left (h1 j hj) h4
            _ = n * F.c j * ν.real (F.ivl j) * (vk j ⬝ᵥ vk j) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_right (hq j hj) h5
      _ ≤ _ := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left h3 hq0
  rw [e1]
  calc _ ≤ ∑ j ∈ F.J, q * (n * F.c j * (v j ⬝ᵥ w) ^ 2) := by
        refine Finset.sum_le_sum fun j hj => ?_
        have h4 : 0 ≤ n * F.c j := mul_nonneg n.cast_nonneg (hF.nonneg j hj)
        calc _ = n * F.c j * ν.real (F.ivl j) * (n * F.c j * (v j ⬝ᵥ w) ^ 2) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (hq j hj) (by positivity)
    _ = q * ∑ j ∈ F.J, n * F.c j * (v j ⬝ᵥ w) ^ 2 := by rw [Finset.mul_sum]
    _ ≤ q * (q * (w ⬝ᵥ w)) := mul_le_mul_of_nonneg_left e2 hq0
    _ = _ := by ring

theorem gA_op (hF : F.Good P) {q : ℝ} (hq0 : 0 ≤ q)
    (hq : ∀ j ∈ F.J, n * F.c j * ν.real (F.ivl j) ≤ q) : OpBound (F.gA ν P n) q :=
  projA_op (one_dot ν P) (F.mat_symm ν P n) (mat_op ν n hF hq0 hq)

theorem fro_mat (hF : F.Good P) (hF' : F'.Good P) :
    2 * fro (F.mat ν P n) (F'.mat ν P n) = F.cov ν n F' := by
  have h1 (B : Matrix (Finset P) (Finset P) ℝ) : fro (F.mat ν P n) B = ∑ j ∈ F.J,
      n * F.c j * (vec ν P (F.l j) (F.r j) ⬝ᵥ B *ᵥ vec ν P (F.l j) (F.r j)) := by
    rw [mat]
    classical
    generalize F.J = J
    induction J using Finset.induction_on with
    | empty => simp [fro]
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi, fro_add, ih, fro_smul, fro_vec]
  rw [h1, cov, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [mat_form, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [vec_dot ν P (hF'.left j hj) (hF'.right j hj) (hF.left i hi) (hF.right i hi), inter_comm]
  simp only [ivl]; ring

/-- **Covariances.** -/
theorem gA_cov (hF : F.Good P) (hF' : F'.Good P) {q : ℝ} (hq0 : 0 ≤ q)
    (hq : ∀ j ∈ F.J, n * F.c j * ν.real (F.ivl j) ≤ q)
    (hq' : ∀ j ∈ F'.J, n * F'.c j * ν.real (F'.ivl j) ≤ q) :
    |gCov (F.gA ν P n) 0 (F'.gA ν P n) 0 - F.cov ν n F'| ≤ 6 * q ^ 2 := by
  have h := gCov_proj_close (b := 0) (b' := 0) (e := 0) (one_dot ν P) (F.mat_symm ν P n)
    (F'.mat_symm ν P n) (mat_op ν n hF hq0 hq) (mat_op ν n hF' hq0 hq') (by simp) (by simp)
  have h0 : projV (one ν P) (0 : Finset P → ℝ) = 0 := by simp [projV]
  rw [h0, gCov_fro, gCov_fro, fro_mat ν n hF hF'] at h
  rw [gCov_fro]
  simpa [gA] using h

end Fam
end OracleCount.RegularSecond.LineFormula
