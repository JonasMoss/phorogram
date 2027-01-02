module

public import RegularSecond.Noise.Proj
public import RegularSecond.Maxima.Gradient

/-! # The quadratic form of a partition

Finitely many atoms c with weights p_c of sum 1, and a map β from atoms to bins. The form is
$\sum_k\langle v_k,w\rangle^2$ with $v_k=\sqrt p(1_{\beta=k}-q_k)$, $q_k$ the weight of bin k. Two of
them have covariance $2J(\beta,\beta')$ up to $6\max q^2$, J the probability that two atoms are in the
same bin of both partitions. -/

open MeasureTheory Real Set Matrix
open scoped BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.LineGap
open Noise

variable {κ : Type*} [Fintype κ] {p : κ → ℝ} {β β' : κ → ℤ} {q : ℝ}

def rootV (p : κ → ℝ) (c : κ) : ℝ := √(p c)

def partS (p : κ → ℝ) (β : κ → ℤ) : Matrix κ κ ℝ :=
  fun c c' => √(p c) * √(p c') * (if β c = β c' then 1 else 0)

/-- The weight of bin k. -/
def binP (p : κ → ℝ) (β : κ → ℤ) (k : ℤ) : ℝ := ∑ c, if β c = k then p c else 0

/-- The matrix of $\sum_k\langle v_k,w\rangle^2$. -/
def partA (p : κ → ℝ) (β : κ → ℤ) : Matrix κ κ ℝ := projA (rootV p) (partS p β)

/-- The probability that two independent atoms are in the same bin of both partitions. -/
def same2 (p : κ → ℝ) (β β' : κ → ℤ) : ℝ :=
  ∑ c, ∑ c', p c * p c' * (if β c = β c' ∧ β' c = β' c' then 1 else 0)

theorem rootV_unit (hp : ∀ c, 0 ≤ p c) (h1 : ∑ c, p c = 1) : rootV p ⬝ᵥ rootV p = 1 := by
  rw [← h1]; exact Finset.sum_congr rfl fun c _ => mul_self_sqrt (hp c)

omit [Fintype κ] in
theorem partS_symm (p : κ → ℝ) (β : κ → ℤ) : (partS p β).IsSymm := by
  ext c c'
  simp only [transpose_apply, partS, eq_comm (a := β c')]; ring

theorem partA_symm (p : κ → ℝ) (β : κ → ℤ) : (partA p β).IsSymm := projA_symm (partS_symm p β)

theorem binP_nonneg (hp : ∀ c, 0 ≤ p c) (β : κ → ℤ) (k : ℤ) : 0 ≤ binP p β k :=
  Finset.sum_nonneg fun c _ => by split_ifs; exacts [hp c, le_rfl]

theorem partS_op (hp : ∀ c, 0 ≤ p c) (hq0 : 0 ≤ q) (hq : ∀ k, binP p β k ≤ q) :
    OpBound (partS p β) q := by
  refine ⟨hq0, fun w => ?_⟩
  have h1 (c : κ) : (∑ c', partS p β c c' * w c') ^ 2 ≤
      p c * (q * ∑ c', if β c = β c' then w c' ^ 2 else 0) := by
    have e : ∑ c', partS p β c c' * w c' =
        √(p c) * ∑ c', (√(p c') * if β c' = β c then 1 else 0) * (if β c = β c' then w c' else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c' _ => ?_
      by_cases h : β c = β c'
      · simp [partS, h]; ring
      · simp [partS, h]
    rw [e, mul_pow, sq_sqrt (hp c)]
    refine mul_le_mul_of_nonneg_left ((Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_) (hp c)
    have h2 : ∑ c', (√(p c') * if β c' = β c then 1 else 0) ^ 2 = binP p β (β c) := by
      refine Finset.sum_congr rfl fun c' _ => ?_
      split_ifs
      · rw [mul_one, sq_sqrt (hp c')]
      · simp
    have h3 : ∑ c', (if β c = β c' then w c' else 0) ^ 2 = ∑ c', if β c = β c' then w c' ^ 2 else 0 :=
      Finset.sum_congr rfl fun c' _ => by split_ifs <;> simp
    rw [h2, h3]
    exact mul_le_mul_of_nonneg_right (hq _) (Finset.sum_nonneg fun c' _ => by split_ifs <;> positivity)
  refine (Finset.sum_le_sum fun c _ => h1 c).trans ?_
  calc _ = q * ∑ c', w c' ^ 2 * binP p β (β c') := by
        simp only [Finset.mul_sum, binP]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c' _ => Finset.sum_congr rfl fun c _ => ?_
        split_ifs <;> ring
    _ ≤ q * ∑ c', w c' ^ 2 * q := by gcongr; exact hq _
    _ = _ := by rw [← Finset.sum_mul]; ring

theorem partA_op (hp : ∀ c, 0 ≤ p c) (h1 : ∑ c, p c = 1) (hq0 : 0 ≤ q) (hq : ∀ k, binP p β k ≤ q) :
    OpBound (partA p β) q :=
  projA_op (rootV_unit hp h1) (partS_symm p β) (partS_op hp hq0 hq)

/-- The increment of the centred partial sums over bin k. -/
def incr (p : κ → ℝ) (β : κ → ℤ) (k : ℤ) (w : κ → ℝ) : ℝ :=
  ∑ c, √(p c) * ((if β c = k then 1 else 0) - binP p β k) * w c

theorem incr_eq (hp : ∀ c, 0 ≤ p c) (k : ℤ) (w : κ → ℝ) :
    incr p β k w = ∑ c, (if β c = k then 1 else 0) * (√(p c) * projV (rootV p) w c) := by
  have h : ∑ c, (if β c = k then 1 else 0) * (√(p c) * projV (rootV p) w c) =
      ∑ c, (if β c = k then 1 else 0) * (√(p c) * w c) - binP p β k * ∑ c, √(p c) * w c := by
    rw [binP, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    have := mul_self_sqrt (hp c)
    simp only [projV, rootV, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, dotProduct]
    split_ifs
    · linear_combination (-(∑ c, √(p c) * w c)) * this
    · simp
  rw [h, incr, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun c _ => by ring

/-- The mean of the form. -/
def partT (p : κ → ℝ) (β : κ → ℤ) : ℝ :=
  (partS p β).trace - rootV p ⬝ᵥ partS p β *ᵥ rootV p

theorem partA_form (hp : ∀ c, 0 ≤ p c) (h1 : ∑ c, p c = 1) {K : Finset ℤ} (hK : ∀ c, β c ∈ K)
    (w : κ → ℝ) : gForm (partA p β) 0 w = ∑ k ∈ K, incr p β k w ^ 2 - partT p β := by
  have h0 : projV (rootV p) (0 : κ → ℝ) = 0 := by simp [projV]
  have h := gForm_proj (rootV_unit hp h1) (partS_symm p β) 0 w
  rw [h0] at h
  rw [partA, h, zero_dotProduct, add_zero, partT]
  congr 1
  set v := projV (rootV p) w
  have h2 (k : ℤ) : incr p β k w ^ 2 = ∑ c, ∑ c',
      (if β c = k then (if β c' = k then √(p c) * v c * (√(p c') * v c') else 0) else 0) := by
    rw [incr_eq hp, pow_two, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun c' _ => ?_
    split_ifs <;> simp [v]
  simp only [h2]
  rw [Finset.sum_comm]
  simp only [dotProduct, mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c' _ => ?_
  rw [Finset.sum_ite_eq K (β c) fun k => if β c' = k then √(p c) * v c * (√(p c') * v c') else 0,
    ite_eq_left (hK c)]
  simp only [partS, eq_comm (a := β c')]
  split_ifs <;> ring

theorem partS_cov (hp : ∀ c, 0 ≤ p c) (β β' : κ → ℤ) :
    gCov (partS p β) 0 (partS p β') 0 = 2 * same2 p β β' := by
  simp only [gCov, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero, same2]
  congr 1
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun c' _ => ?_
  have h1 := mul_self_sqrt (hp c)
  have h2 := mul_self_sqrt (hp c')
  by_cases a : β c = β c' <;> by_cases b : β' c = β' c' <;> simp only [partS, a, b] <;> simp
  linear_combination (√(p c') * √(p c')) * h1 + p c * h2

theorem partA_cov (hp : ∀ c, 0 ≤ p c) (h1 : ∑ c, p c = 1) (hq0 : 0 ≤ q) (hq : ∀ k, binP p β k ≤ q)
    (hq' : ∀ k, binP p β' k ≤ q) :
    |gCov (partA p β) 0 (partA p β') 0 - 2 * same2 p β β'| ≤ 6 * q ^ 2 := by
  have h0 : projV (rootV p) (0 : κ → ℝ) = 0 := by simp [projV]
  have h := gCov_proj_close (rootV_unit hp h1) (partS_symm p β) (partS_symm p β')
    (partS_op hp hq0 hq) (partS_op hp hq0 hq') (b := 0) (b' := 0) (e := 0) (by simp) (by simp)
  rw [h0, partS_cov hp] at h
  simpa [partA] using h

theorem same2_nonneg (hp : ∀ c, 0 ≤ p c) (β β' : κ → ℤ) : 0 ≤ same2 p β β' :=
  Finset.sum_nonneg fun c _ => Finset.sum_nonneg fun c' _ =>
    mul_nonneg (mul_nonneg (hp c) (hp c')) (by split_ifs <;> norm_num)

theorem same2_le (hp : ∀ c, 0 ≤ p c) (h1 : ∑ c, p c = 1) (hq : ∀ k, binP p β k ≤ q) :
    same2 p β β' ≤ q := by
  calc _ ≤ ∑ c, p c * binP p β (β c) := by
        refine Finset.sum_le_sum fun c _ => ?_
        rw [binP, Finset.mul_sum]
        refine Finset.sum_le_sum fun c' _ => ?_
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (hp c)
        by_cases h : β c = β c'
        · rw [ite_eq_left h.symm]
          exact mul_le_of_le_one_right (hp c') (by split_ifs <;> norm_num)
        · rw [ite_eq_right fun h' => h h'.1, ite_eq_right fun h' => h h'.symm, mul_zero]
    _ ≤ ∑ c, p c * q := Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (hq _) (hp c)
    _ = q := by rw [← Finset.sum_mul, h1, one_mul]

/-- What the second partition splits. -/
theorem same2_diff (p : κ → ℝ) (β β' : κ → ℤ) : same2 p β β - same2 p β β' =
    ∑ c, p c * ∑ c', if β c' = β c ∧ β' c' ≠ β' c then p c' else 0 := by
  simp only [same2, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun c' _ => ?_
  by_cases a : β c = β c' <;> by_cases b : β' c = β' c' <;> simp [a, b, Ne.symm]

end OracleCount.RegularSecond.LineGap
