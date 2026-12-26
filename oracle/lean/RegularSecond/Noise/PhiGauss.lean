module

public import RegularSecond.Noise.Phi

/-! # The Gaussian version of the local form is a linear plus quadratic form -/

open MeasureTheory Set Filter Real Matrix
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Noise

variable {f f' : ℝ → ℝ} {K n m M r : ℕ} {a : ℕ → ℝ} {v : ℝ}

theorem band_regroup (z z' : ℕ → ℝ) (m : ℕ) :
    ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, coef K a m i j *
      ((∑ k ∈ Finset.Ico (i * r) ((i + 1) * r), z k) * ∑ k ∈ Finset.Ico (j * r) ((j + 1) * r), z' k) =
    ∑ k ∈ Finset.range (m * r), ∑ k' ∈ Finset.range (m * r),
      coef K a m (k / r) (k' / r) * (z k * z' k') := by
  have h1 (i : ℕ) : ∑ j ∈ Finset.range m, coef K a m i j *
      ((∑ k ∈ Finset.Ico (i * r) ((i + 1) * r), z k) *
        ∑ k ∈ Finset.Ico (j * r) ((j + 1) * r), z' k) =
      (∑ k' ∈ Finset.range (m * r), coef K a m i (k' / r) * z' k') *
        ∑ k ∈ Finset.Ico (i * r) ((i + 1) * r), z k := by
    rw [← regroup (fun j => coef K a m i j) z' m, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [Finset.sum_congr rfl fun i _ => h1 i,
    regroup (fun i => ∑ k' ∈ Finset.range (m * r), coef K a m i (k' / r) * z' k') z m]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun k' _ => by ring

theorem quad_grid (z : Fin M → ℝ) (hd : m * r = M) (hn : 0 < n) (hm : 0 < m)
    (Z : ℕ → ℝ) (hZ : ∀ k : Fin M, Z k = √n * √(pr f M k) * z k) :
    z ⬝ᵥ gridA K a f n M m *ᵥ z = m / n ^ 2 * ∑ k ∈ Finset.range (m * r),
      ∑ k' ∈ Finset.range (m * r), coef K a m (k / r) (k' / r) * (Z k * Z k') := by
  subst hd
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have h1 : √(n:ℝ) * √n = n := mul_self_sqrt hn'.le
  rw [← Fin.sum_univ_eq_sum_range fun k => ∑ k' ∈ Finset.range (m * r),
    coef K a m (k / r) (k' / r) * (Z k * Z k')]
  simp only [dotProduct, mulVec, Finset.mul_sum, gridA, Nat.mul_div_cancel_left r hm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Fin.sum_univ_eq_sum_range fun k' => (m:ℝ) / n ^ 2 * (coef K a m (k / r) (k' / r) *
    (Z k * Z k'))]
  refine Finset.sum_congr rfl fun k' _ => ?_
  rw [hZ, hZ]
  field_simp
  linear_combination (-(coef K a m (k / r) (k' / r) * √(pr f (m * r) k) * √(pr f (m * r) k')) *
    z k * z k') * h1

theorem gForm_eq_Phi (hf : UnitDensity f f') (hm : 0 < m) (hn : 0 < n) (hM : 0 < M) (hd : m ∣ M)
    (w : Fin M → ℝ) :
    gForm (frA K a f n M m) (frB v f n M m) w = Phi K a v f n M m (gcum f n M w) := by
  obtain ⟨r, hrM⟩ := hd
  have hr : 0 < r := by
    rcases Nat.eq_zero_or_pos r with h | h
    · rw [h, mul_zero] at hrM; omega
    · exact h
  have hdiv : M / m = r := by rw [hrM, Nat.mul_div_cancel_left r hm]
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have h1 : √(n:ℝ) * √n = n := mul_self_sqrt hn'.le
  set u := rootPr f M
  set y := projV u w
  set Z := fine f n M w
  have hZ (k : Fin M) : Z k = √n * √(pr f M k) * y k := by simp only [Z, fine, k.isLt, dite_true]; rfl
  have hx : ∀ j ∈ Finset.range m, inc (gcum f n M w) r j =
      ∑ k ∈ Finset.Ico (j * r) ((j + 1) * r), Z k := fun j hj =>
    inc_gcum hf w (Nat.mul_le_mul_right r j.le_succ)
      (by rw [hrM]; exact Nat.mul_le_mul_right r (Finset.mem_range.mp hj))
  have hx1 : ∀ k ∈ Finset.range M, inc (gcum f n M w) 1 k = Z k := fun k hk => by
    have := inc_gcum hf (n := n) w (s := k) (t := k + 1) k.le_succ (Finset.mem_range.mp hk)
    rw [inc, mul_one, mul_one, this]; simp [Z]
  -- the quadratic part
  have q1 : bandForm K a n m (inc (gcum f n M w) r) = y ⬝ᵥ gridA K a f n M m *ᵥ y := by
    rw [quad_grid y hrM.symm hn hm Z hZ, ← band_regroup, bandForm]
    congr 1
    refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
    rw [hx i hi, hx j hj, mul_assoc]
  -- the mean
  have q2 : bandMean K a f n m = (gridA K a f n M m).trace - u ⬝ᵥ gridA K a f n M m *ᵥ u := by
    have s1 : u ⬝ᵥ gridA K a f n M m *ᵥ u = m / n ^ 2 * ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m,
        coef K a m i j * ((√n * pr f m i) * (√n * pr f m j)) := by
      rw [quad_grid u hrM.symm hn hm (fun k => √n * pr f M k) (fun k => by
        rw [show u k = √(pr f M k) from rfl, mul_assoc, mul_self_sqrt (hf.pr_nonneg M _)]),
        ← band_regroup]
      congr 1
      refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
      rw [← Finset.mul_sum, ← Finset.mul_sum, hrM, pr_block hf hm hr (Finset.mem_range.mp hi),
        pr_block hf hm hr (Finset.mem_range.mp hj)]
    have s2 : (gridA K a f n M m).trace = m / n * ∑ i ∈ Finset.range m, coef K a m i i * pr f m i := by
      have : ∑ i ∈ Finset.range m, coef K a m i i * pr f m i =
          ∑ k ∈ Finset.range M, coef K a m (k / r) (k / r) * pr f M k := by
        rw [hrM, ← regroup (fun i => coef K a m i i)]
        exact Finset.sum_congr rfl fun i hi => by rw [pr_block hf hm hr (Finset.mem_range.mp hi)]
      rw [this, Finset.mul_sum, trace, ← Fin.sum_univ_eq_sum_range fun k =>
        (m:ℝ) / n * (coef K a m (k / r) (k / r) * pr f M k)]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [diag_apply, gridA, hdiv, mul_self_sqrt (hf.pr_nonneg M _)]; ring
    have s3 : ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, coef K a m i j *
        ((√n * pr f m i) * (√n * pr f m j)) = n * ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m,
        coef K a m i j * (pr f m i * pr f m j) := by
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      linear_combination (coef K a m i j * pr f m i * pr f m j) * h1
    have s4 : ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, coef K a m i j *
        ((if i = j then pr f m i else 0) - pr f m i * pr f m j) =
        ∑ i ∈ Finset.range m, coef K a m i i * pr f m i -
        ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, coef K a m i j * (pr f m i * pr f m j) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero, Finset.sum_ite_eq, hi, ite_true]
    rw [s1, s2, s3, bandMean, s4]
    field_simp
  -- the linear part
  have l1 (m' r' : ℕ) (hm' : 0 < m') (hr' : 0 < r') (hM' : M = m' * r') :
      gridB v f n M m' ⬝ᵥ y = v * linPart f n m' fun j =>
        ∑ k ∈ Finset.Ico (j * r') ((j + 1) * r'), Z k := by
    have hd' : M / m' = r' := by rw [hM', Nat.mul_div_cancel_left r' hm']
    rw [linPart, regroup (fun j => pr f m' j), ← hM', dotProduct,
      ← Fin.sum_univ_eq_sum_range fun k => pr f m' (k / r') * Z k, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have : v / √n = v / n * √n := by
      have : √(n:ℝ) ≠ 0 := by positivity
      field_simp; linear_combination (-v) * h1
    rw [hZ, gridB, hd', this]; ring
  have l2 : linPart f n m (inc (gcum f n M w) r) = linPart f n m fun j =>
      ∑ k ∈ Finset.Ico (j * r) ((j + 1) * r), Z k := by
    unfold linPart; congr 1; exact Finset.sum_congr rfl fun j hj => by rw [hx j hj]
  have l3 : linPart f n M (inc (gcum f n M w) 1) = linPart f n M fun j =>
      ∑ k ∈ Finset.Ico (j * 1) ((j + 1) * 1), Z k := by
    unfold linPart; congr 1; exact Finset.sum_congr rfl fun j hj => by rw [hx1 j hj]; simp
  rw [frA, frB, gForm_proj (rootPr_unit hf hM) (gridA_symm K a f n M m), Phi, hdiv, q1, q2,
    sub_dotProduct, l1 m r hm hr hrM, l1 M 1 hM one_pos (mul_one M).symm, l2, l3]
  ring

end OracleCount.RegularSecond.Noise
