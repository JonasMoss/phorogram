module

public import RegularSecond.Select.Unit
public import RegularSecond.Noise.LinLimit
public import RegularSecond.Maxima.Main

/-! # The forms of all grids in one normal vector

M is a common multiple of the numbers of bins. Cell k of the grid with M bins has probability π_k,
and the count of bin j of a coarser grid is $\sqrt n\sum_{k\in j}\sqrt{\pi_k}w_k$ in the Gaussian
model. -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Noise

variable {f : ℝ → ℝ} {F v : ℝ} {K n m m' M : ℕ} {a : ℕ → ℝ}

/-- The matrix of the quadratic part. -/
def gridA (K : ℕ) (a : ℕ → ℝ) (f : ℝ → ℝ) (n M m : ℕ) : Matrix (Fin M) (Fin M) ℝ := fun k k' =>
  m / n * (√(pr f M k) * √(pr f M k')) * coef K a m (k / (M / m)) (k' / (M / m))

/-- The coefficients of the linear part, with f_m for f_m - f. -/
def gridB (v : ℝ) (f : ℝ → ℝ) (n M m : ℕ) : Fin M → ℝ := fun k =>
  v / √n * √(pr f M k) * (m * pr f m (k / (M / m)))

theorem coef_symm (K : ℕ) (a : ℕ → ℝ) (m i j : ℕ) : coef K a m i j = coef K a m j i := by
  unfold coef
  by_cases h : i = j
  · subst h; rfl
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
    congr 1
    simp only [lag]; omega

theorem gridA_symm (K : ℕ) (a : ℕ → ℝ) (f : ℝ → ℝ) (n M m : ℕ) : (gridA K a f n M m).IsSymm := by
  ext k k'
  simp only [Matrix.transpose_apply, gridA]
  rw [coef_symm, mul_comm (√(pr f M k')) ]

theorem pr_nonneg (h0 : ∀ x, 0 ≤ f x) (M k : ℕ) : 0 ≤ pr f M k := mass_nonneg h0 _

theorem pr_le (hf : Flat f F) (hM : 0 < M) (k : ℕ) : pr f M k ≤ F / M := by
  have := norm_setIntegral_le_of_norm_le_const (C := F) (f := f)
    (volume_ucell_ne M k).lt_top fun x _ => hf.bdd x
  rw [volume_ucell hM, mul_one_div] at this
  exact (le_abs_self _).trans this

/-- Row sums of the band. -/
theorem band_sum (ha : ∀ l, K < l → a l = 0) (hf : Flat f F) (h0 : ∀ x, 0 ≤ f x) (hm : 0 < m)
    (hM : 0 < M) (hd : m ∣ M) (i : ℕ) :
    ∑ k : Fin M, |coef K a m i (k / (M / m))| * pr f M k ≤ coefB K a * (2 * K + 1) * F / m := by
  obtain ⟨r, rfl⟩ := hd
  have hr : 0 < r := Nat.pos_of_mul_pos_left hM
  rw [Nat.mul_div_cancel_left r hm]
  have hF := hf.F_nonneg
  have hB := coefB_nonneg K a
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  rw [Fin.sum_univ_eq_sum_range fun k => |coef K a m i (k / r)| * pr f (m * r) k]
  have h1 : ∀ k ∈ Finset.range (m * r), |coef K a m i (k / r)| * pr f (m * r) k ≤
      if k ∈ Finset.Ico ((i - K) * r) ((i + K + 1) * r) then coefB K a * (F / (m * r)) else 0 := by
    intro k _
    split_ifs with hk
    · have := pr_le hf hM k
      push_cast at this
      exact mul_le_mul (coef_le ha _ _ _) this (pr_nonneg h0 _ _) hB
    · rw [coef_far ha, abs_zero, zero_mul]
      by_contra hc
      refine hk (Finset.mem_Ico.mpr ?_)
      have h23 : i - K ≤ k / r ∧ k / r < i + K + 1 := by
        generalize k / r = q at hc
        simp only [lag] at hc; omega
      obtain ⟨h2, h3⟩ := h23
      exact ⟨(Nat.le_div_iff_mul_le hr).mp h2, (Nat.div_lt_iff_lt_mul hr).mp h3⟩
  refine (Finset.sum_le_sum h1).trans ?_
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  have h4 : ((Finset.filter (fun k => k ∈ Finset.Ico ((i - K) * r) ((i + K + 1) * r))
      (Finset.range (m * r))).card : ℝ) ≤ (2 * K + 1) * r := by
    have h5 := Finset.card_le_card (show Finset.filter
      (fun k => k ∈ Finset.Ico ((i - K) * r) ((i + K + 1) * r)) (Finset.range (m * r)) ⊆
      Finset.Ico ((i - K) * r) ((i + K + 1) * r) from fun k hk => (Finset.mem_filter.mp hk).2)
    rw [Nat.card_Ico, ← Nat.sub_mul] at h5
    have h6 : i + K + 1 - (i - K) ≤ 2 * K + 1 := by omega
    exact_mod_cast h5.trans (Nat.mul_le_mul_right r h6)
  calc _ ≤ ((2 * K + 1) * r) * (coefB K a * (F / (m * r))) := by gcongr
    _ = _ := by field_simp

theorem gridA_op (ha : ∀ l, K < l → a l = 0) (hf : Flat f F) (h0 : ∀ x, 0 ≤ f x) (hm : 0 < m)
    (hM : 0 < M) (hd : m ∣ M) (hn : 0 < n) :
    OpBound (gridA K a f n M m) (coefB K a * (2 * K + 1) * F / n) := by
  have hF := hf.F_nonneg
  have hB := coefB_nonneg K a
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  set R := coefB K a * (2 * K + 1) * F / m
  have hR : 0 ≤ R := by positivity
  refine ⟨by positivity, fun w => ?_⟩
  let c (k k' : Fin M) := |coef K a m (k / (M / m)) (k' / (M / m))|
  have h1 (k : Fin M) : (∑ k', gridA K a f n M m k k' * w k') ^ 2 ≤
      (m / n) ^ 2 * pr f M k * (R * ∑ k', c k k' * w k' ^ 2) := by
    have e : ∑ k', gridA K a f n M m k k' * w k' = m / n * √(pr f M k) *
        ∑ k' : Fin M, √(pr f M k') * coef K a m (k / (M / m)) (k' / (M / m)) * w k' := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k' _ => by rw [gridA]; ring
    have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun k' : Fin M => √(c k k') * √(pr f M k')) (fun k' => √(c k k') * |w k'|)
    have h3 : |∑ k' : Fin M, √(pr f M k') * coef K a m (k / (M / m)) (k' / (M / m)) * w k'| ≤
        ∑ k' : Fin M, √(c k k') * √(pr f M k') * (√(c k k') * |w k'|) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k' _ => ?_)
      have : √(c k k') * √(c k k') = c k k' := Real.mul_self_sqrt (abs_nonneg _)
      rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      refine le_of_eq ?_
      calc _ = √(pr f M k') * c k k' * |w k'| := rfl
        _ = _ := by linear_combination -(√(pr f M k') * |w k'|) * this
    have h4 : ∑ k' : Fin M, (√(c k k') * √(pr f M k')) ^ 2 ≤ R := by
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun k' _ => ?_))
        (band_sum ha hf h0 hm hM hd (k / (M / m)))
      rw [mul_pow, Real.sq_sqrt (abs_nonneg _), Real.sq_sqrt (pr_nonneg h0 _ _)]
    have h5 : ∑ k', (√(c k k') * |w k'|) ^ 2 = ∑ k', c k k' * w k' ^ 2 :=
      Finset.sum_congr rfl fun k' _ => by rw [mul_pow, Real.sq_sqrt (abs_nonneg _), sq_abs]
    rw [e, mul_pow, mul_pow, Real.sq_sqrt (pr_nonneg h0 _ _)]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (sq_nonneg _) (pr_nonneg h0 _ _))
    rw [← sq_abs]
    refine (pow_le_pow_left₀ (abs_nonneg _) h3 2).trans (h2.trans ?_)
    rw [h5]
    exact mul_le_mul_of_nonneg_right h4
      (Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (sq_nonneg _))
  refine (Finset.sum_le_sum fun k _ => h1 k).trans ?_
  have e2 : ∑ k : Fin M, (m / n:ℝ) ^ 2 * pr f M k * (R * ∑ k', c k k' * w k' ^ 2) =
      (m / n) ^ 2 * R * ∑ k', w k' ^ 2 * ∑ k : Fin M, c k k' * pr f M k := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have h6 (k' : Fin M) : ∑ k : Fin M, c k k' * pr f M k ≤ R := by
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun k _ => ?_))
      (band_sum ha hf h0 hm hM hd (k' / (M / m)))
    simp only [c]; rw [coef_symm]
  rw [e2]
  calc _ ≤ (m / n:ℝ) ^ 2 * R * ∑ k', w k' ^ 2 * R := by
        gcongr with k' _
        exact h6 k'
    _ = _ := by rw [← Finset.sum_mul]; simp only [R]; field_simp

end OracleCount.RegularSecond.Noise
