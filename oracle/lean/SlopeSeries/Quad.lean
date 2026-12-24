module

public import SlopeSeries.System

/-! # Polynomials of degree two plus cosines

`quadCos` is 1, x, x², cos πx, cos 2πx, .... Beyond the frequency m, the cosine coefficients of
g = t₀ + t₁ x + t₂ x² + Σ_{k ≤ m} s_k cos πkx are ±2√2 t₂ (πk)⁻² for even k and ±2√2 (t₁+t₂)(πk)⁻² for
odd k. So they are controlled by those in (m, 3m], which gives the Bernstein inequality
∫ g'² ≤ 820 m² ∫ g² (`quad_bernstein`). -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.SlopeSeries
open GeneralPilot SharpRisk FrequencyRule SlopeRule
variable {m k : ℕ}

/-- 1, x, x², and the cosines. -/
def quadCos : ℕ → ℝ → ℝ
  | 0 => fun _ => 1
  | 1 => fun x => x
  | 2 => fun x => x ^ 2
  | k+3 => cosB (k+1)

theorem cosB_smooth (k : ℕ) : ContDiff ℝ 1 (cosB k) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have : cosB 0 = fun _ => 1 := funext cosB_zero
    rw [this]; exact contDiff_const
  · have e : cosB k = fun x => √2 * Real.cos (Real.pi * k * x) := by
      funext x; simp [cosB, hk.ne']
    rw [e]; fun_prop

theorem quadCos_smooth : ∀ k, ContDiff ℝ 1 (quadCos k)
  | 0 => contDiff_const
  | 1 => contDiff_id
  | 2 => contDiff_id.pow 2
  | k+3 => cosB_smooth (k+1)

/-! ### Coefficients -/

theorem ends (hk : 0 < k) : cosB k 0 = √2 ∧ cosB k 1 = √2 * (-1) ^ k := by
  simp [cosB, hk.ne', mul_comm Real.pi, Real.cos_nat_mul_pi]

theorem coef_x (hk : 0 < k) : coef (fun x => x) k = √2 * ((-1) ^ k - 1) / (Real.pi * k) ^ 2 := by
  have hp : Real.pi * k ≠ 0 := by have := Real.pi_pos; positivity
  have h (x : ℝ) : HasDerivAt (fun x => x * sinB k x / (Real.pi * k) + cosB k x / (Real.pi * k) ^ 2)
      (x * cosB k x) x := by
    refine ((((hasDerivAt_id' x).mul (sinB_deriv hk x)).div_const _).add
      ((cosB_deriv hk x).div_const _)).congr_deriv ?_
    field_simp; ring
  rw [coef, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => h x)
    (Continuous.intervalIntegrable (by fun_prop) _ _), (sinB_ends k).1, (sinB_ends k).2, (ends hk).1,
    (ends hk).2]
  field_simp; ring

theorem coef_sq (hk : 0 < k) : coef (fun x => x ^ 2) k = 2 * √2 * (-1) ^ k / (Real.pi * k) ^ 2 := by
  have hp : Real.pi * k ≠ 0 := by have := Real.pi_pos; positivity
  have h (x : ℝ) : HasDerivAt (fun x => x ^ 2 * sinB k x / (Real.pi * k) +
      2 * (x * cosB k x) / (Real.pi * k) ^ 2 - 2 * sinB k x / (Real.pi * k) ^ 3)
      (x ^ 2 * cosB k x) x := by
    refine (((((hasDerivAt_id' x).fun_pow 2).mul (sinB_deriv hk x)).div_const _).add
      ((((hasDerivAt_id' x).mul (cosB_deriv hk x)).const_mul 2).div_const _)).sub
      (((sinB_deriv hk x).const_mul 2).div_const _) |>.congr_deriv ?_
    field_simp; ring
  rw [coef, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => h x)
    (Continuous.intervalIntegrable (by fun_prop) _ _), (sinB_ends k).1, (sinB_ends k).2, (ends hk).2]
  field_simp; ring

/-- Σ_{j ≤ m+2} t_j `quadCos` j. -/
def quadSum (m : ℕ) (t : ℕ → ℝ) (x : ℝ) : ℝ := ∑ j ∈ Finset.range (m+3), t j * quadCos j x

theorem quadSum_smooth (m : ℕ) (t : ℕ → ℝ) : ContDiff ℝ 1 (quadSum m t) := by
  unfold quadSum
  exact ContDiff.sum fun j _ => contDiff_const.mul (quadCos_smooth j)

theorem quadSum_eq (m : ℕ) (t : ℕ → ℝ) (x : ℝ) : quadSum m t x =
    ∑ j ∈ Finset.range m, t (j+3) * cosB (j+1) x + t 2 * x ^ 2 + t 1 * x + t 0 := by
  rw [quadSum, Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_range_succ']
  simp [quadCos]

theorem quad_coef (m : ℕ) (t : ℕ → ℝ) (hk : 0 < k) : coef (quadSum m t) k =
    (if k ≤ m then t (k+2) else 0) + (√2 / (Real.pi * k) ^ 2) *
      ((-1) ^ k * (t 1 + 2 * t 2) - t 1) := by
  have i1 (j : ℕ) : IntervalIntegrable (fun x => t (j+3) * (cosB (j+1) x * cosB k x)) volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have i2 : IntervalIntegrable (fun x => t 2 * (x ^ 2 * cosB k x)) volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have i3 : IntervalIntegrable (fun x => t 1 * (x * cosB k x)) volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have i4 : IntervalIntegrable (fun x => t 0 * (cosB 0 x * cosB k x)) volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have i1' : IntervalIntegrable (fun x => ∑ j ∈ Finset.range m, t (j+3) * (cosB (j+1) x * cosB k x))
      volume 0 1 := Continuous.intervalIntegrable (by fun_prop) _ _
  have e : coef (quadSum m t) k = ∫ x in (0:ℝ)..1, (∑ j ∈ Finset.range m,
      t (j+3) * (cosB (j+1) x * cosB k x) + t 2 * (x ^ 2 * cosB k x) + t 1 * (x * cosB k x) +
      t 0 * (cosB 0 x * cosB k x)) := by
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp only [quadSum_eq, cosB_zero, add_mul, Finset.sum_mul, mul_assoc, one_mul]
  rw [e, intervalIntegral.integral_add ((i1'.add i2).add i3) i4,
    intervalIntegral.integral_add (i1'.add i2) i3, intervalIntegral.integral_add i1' i2,
    intervalIntegral.integral_finsetSum fun j _ => i1 j]
  simp only [intervalIntegral.integral_const_mul]
  have c1 := coef_x hk
  have c2 := coef_sq hk
  simp only [coef] at c1 c2
  rw [c1, c2, cosB_ortho, ite_eq_right hk.ne, mul_zero, add_zero]
  have e2 : ∑ j ∈ Finset.range m, t (j+3) * ∫ x in (0:ℝ)..1, cosB (j+1) x * cosB k x =
      if k ≤ m then t (k+2) else 0 := by
    simp only [cosB_ortho, mul_ite, mul_one, mul_zero]
    split_ifs with h
    · rw [Finset.sum_eq_single (k-1)]
      · rw [ite_eq_left (by omega)]; congr 1; omega
      · intro j _ hj; exact ite_eq_right (by omega)
      · intro hj; exact absurd (Finset.mem_range.mpr (by omega)) hj
    · exact Finset.sum_eq_zero fun j hj => ite_eq_right (by have := Finset.mem_range.mp hj; omega)
  rw [e2]; ring

/-! ### The Bernstein inequality -/

/-- The energy of the coefficients of 1, x, x² beyond the cosines. -/
def ends2 (t : ℕ → ℝ) : ℝ := t 2 ^ 2 + (t 1 + t 2) ^ 2

theorem tail_coef (t : ℕ → ℝ) (hk : m < k) : coef (quadSum m t) k ^ 2 =
    8 * (if Even k then t 2 ^ 2 else (t 1 + t 2) ^ 2) / (Real.pi * k) ^ 4 := by
  rw [quad_coef m t (by omega), ite_eq_right (by omega), zero_add, mul_pow, div_pow,
    Real.sq_sqrt zero_le_two]
  split_ifs with h
  · rw [h.neg_one_pow]; ring
  · rw [(Nat.not_even_iff_odd.mp h).neg_one_pow]; ring

theorem ends2_le (hm : 0 < m) (t : ℕ → ℝ) : ends2 t ≤
    (81 * Real.pi ^ 4 / 8) * m ^ 3 * ∫ x in (0:ℝ)..1, quadSum m t x ^ 2 := by
  have hp := Real.pi_pos
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hL := FrequencyRule.cont_memLp (quadSum_smooth m t).continuous
  have h1 := cos_bessel hL (3*m+1)
  let w (k : ℕ) := coef (quadSum m t) k ^ 2
  have h2 : ∑ i ∈ Finset.range m, (w (m+1+2*i) + w (m+1+2*i+1)) ≤ ∑ k ∈ Finset.range (3*m+1), w k := by
    have h3 (N : ℕ) : ∑ i ∈ Finset.range N, (w (m+1+2*i) + w (m+1+2*i+1)) =
        ∑ k ∈ Finset.Ico (m+1) (m+1+2*N), w k := by
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_range_succ, ih, show m+1+2*(N+1) = (m+1+2*N+1)+1 by ring,
          Finset.sum_Ico_succ_top (by omega), Finset.sum_Ico_succ_top (by omega)]
        ring
    rw [h3]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => ?_) fun _ _ _ => sq_nonneg _
    have := Finset.mem_Ico.mp hk
    exact Finset.mem_range.mpr (by omega)
  have h4 (i : ℕ) (hi : i ∈ Finset.range m) :
      8 * ends2 t / (Real.pi * (3*m)) ^ 4 ≤ w (m+1+2*i) + w (m+1+2*i+1) := by
    have hi := Finset.mem_range.mp hi
    have k1 (k : ℕ) (hk : m < k) (hk' : k ≤ 3*m) :
        8 * (if Even k then t 2 ^ 2 else (t 1 + t 2) ^ 2) / (Real.pi * (3*m)) ^ 4 ≤ w k := by
      simp only [w]
      rw [tail_coef t hk]
      have a1 : (k:ℝ) ≤ 3*m := by exact_mod_cast hk'
      have a2 : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
      have a3 : 0 ≤ (if Even k then t 2 ^ 2 else (t 1 + t 2) ^ 2) := by split_ifs <;> positivity
      gcongr
    have k2 := k1 (m+1+2*i) (by omega) (by omega)
    have k3 := k1 (m+1+2*i+1) (by omega) (by omega)
    refine le_trans (le_of_eq ?_) (add_le_add k2 k3)
    rw [← add_div, ← mul_add]
    congr 2
    by_cases h : Even (m+1+2*i)
    · rw [ite_eq_left h, ite_eq_right (by rw [Nat.even_add_one]; exact not_not.mpr h)]; rfl
    · rw [ite_eq_right h, ite_eq_left (by rw [Nat.even_add_one]; exact h), ends2]; ring
  have h5 := Finset.card_nsmul_le_sum _ _ _ h4
  rw [Finset.card_range, nsmul_eq_mul] at h5
  have h6 := (h5.trans h2).trans h1
  have h7 : (m:ℝ) * (8 * ends2 t / (Real.pi * (3*m)) ^ 4) =
      ends2 t / ((81 * Real.pi ^ 4 / 8) * m ^ 3) := by field_simp; ring
  rw [h7, div_le_iff₀ (by positivity)] at h6
  linarith

/-- **The Bernstein inequality** for 1, x, x² and the cosines of frequency at most m. -/
theorem quad_bernstein (hm : 0 < m) (t : ℕ → ℝ) : ∫ x in (0:ℝ)..1, deriv (quadSum m t) x ^ 2 ≤
    820 * m ^ 2 * ∫ x in (0:ℝ)..1, quadSum m t x ^ 2 := by
  have hp := Real.pi_pos
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hs := quadSum_smooth m t
  set g := quadSum m t
  set I := ∫ x in (0:ℝ)..1, g x ^ 2
  have hac : AbsolutelyContinuousOnInterval g 0 1 := by
    obtain ⟨K, hK⟩ := hs.contDiffOn.exists_lipschitzOnWith (n := 1) (by norm_num)
      (convex_uIcc 0 1) isCompact_uIcc
    exact hK.absolutelyContinuousOnInterval
  have hd := FrequencyRule.cont_memLp (hs.continuous_deriv le_rfl)
  have hE := ends2_le hm t
  have hE0 : 0 ≤ ends2 t := by unfold ends2; positivity
  have hpi : Real.pi ^ 2 ≤ 10 := by nlinarith [Real.pi_lt_d2]
  refine le_trans (b := 82 * Real.pi ^ 2 * m ^ 2 * I)
    (le_of_tendsto' (sin_parseval hd).tendsto_sum_nat fun N => ?_) ?_
  · have h1 : ∑ k ∈ Finset.range N, (∫ x in (0:ℝ)..1, deriv g x * sinB k x) ^ 2 ≤
        ∑ k ∈ Finset.Icc 1 (m+N), (Real.pi * k * coef g k) ^ 2 := by
      have e0 : (∫ x in (0:ℝ)..1, deriv g x * sinB 0 x) ^ 2 = 0 := by simp [sinB]
      have h2 : ∑ k ∈ Finset.range N, (∫ x in (0:ℝ)..1, deriv g x * sinB k x) ^ 2 ≤
          ∑ k ∈ insert 0 (Finset.Icc 1 (m+N)), (∫ x in (0:ℝ)..1, deriv g x * sinB k x) ^ 2 := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => ?_) fun _ _ _ => sq_nonneg _
        have := Finset.mem_range.mp hk
        simp only [Finset.mem_insert, Finset.mem_Icc]; omega
      rw [Finset.sum_insert (by simp), e0, zero_add] at h2
      refine h2.trans (le_of_eq (Finset.sum_congr rfl fun k hk => ?_))
      rw [coef_deriv hac (Finset.mem_Icc.mp hk).1, neg_sq]
    refine h1.trans ?_
    rw [sum_split _ (Nat.le_add_right m N)]
    have h3 : ∑ k ∈ Finset.Icc 1 m, (Real.pi * k * coef g k) ^ 2 ≤ (Real.pi * m) ^ 2 * I := by
      have h4 : ∑ k ∈ Finset.Icc 1 m, coef g k ^ 2 ≤ I := by
        refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => ?_)
          fun _ _ _ => sq_nonneg _) (cos_bessel (FrequencyRule.cont_memLp hs.continuous) (m+1))
        have := Finset.mem_Icc.mp hk
        exact Finset.mem_range.mpr (by omega)
      refine le_trans ?_ (mul_le_mul_of_nonneg_left h4 (sq_nonneg _))
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk => ?_
      have : (k:ℝ) ≤ m := by exact_mod_cast (Finset.mem_Icc.mp hk).2
      rw [mul_pow _ (coef g k)]
      gcongr
    have h5 : ∑ k ∈ Finset.Ioc m (m+N), (Real.pi * k * coef g k) ^ 2 ≤
        8 * ends2 t / Real.pi ^ 2 * (m:ℝ)⁻¹ := by
      have h6 := sum_Ioc_inv_sq_le_sub (α := ℝ) hm.ne' (Nat.le_add_right m N)
      have h7 : (0:ℝ) ≤ ((m+N : ℕ):ℝ)⁻¹ := by positivity
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (h6.trans (sub_le_self _ h7)) (by positivity))
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk => ?_
      have hk := (Finset.mem_Ioc.mp hk).1
      have hk' : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
      rw [mul_pow _ (coef g k), tail_coef t hk]
      have a1 : (if Even k then t 2 ^ 2 else (t 1 + t 2) ^ 2) ≤ ends2 t := by
        unfold ends2; split_ifs <;> nlinarith [sq_nonneg (t 2), sq_nonneg (t 1 + t 2)]
      calc _ = 8 * (if Even k then t 2 ^ 2 else (t 1 + t 2) ^ 2) / Real.pi ^ 2 * ((k:ℝ) ^ 2)⁻¹ := by
            field_simp
        _ ≤ _ := by gcongr
    have h8 : 8 * ends2 t / Real.pi ^ 2 * (m:ℝ)⁻¹ ≤ 81 * Real.pi ^ 2 * m ^ 2 * I := by
      calc _ ≤ 8 * ((81 * Real.pi ^ 4 / 8) * m ^ 3 * I) / Real.pi ^ 2 * (m:ℝ)⁻¹ := by gcongr
        _ = _ := by field_simp
    calc _ ≤ (Real.pi * m) ^ 2 * I + 81 * Real.pi ^ 2 * m ^ 2 * I := add_le_add h3 (h5.trans h8)
      _ = _ := by ring
  · have hI : 0 ≤ I := intervalIntegral.integral_nonneg zero_le_one fun _ _ => sq_nonneg _
    have : 82 * Real.pi ^ 2 ≤ 820 := by linarith
    gcongr

/-- 1, x, x² and the cosines are linearly independent. -/
theorem quad_indep (t : ℕ → ℝ) (h : ∫ x in (0:ℝ)..1, quadSum m t x ^ 2 = 0) :
    ∀ j < m+3, t j = 0 := by
  -- Pad to a positive frequency.
  let t' (j : ℕ) := if j < m+3 then t j else 0
  have e : quadSum (m+1) t' = quadSum m t := by
    funext x
    rw [quadSum, show m+1+3 = (m+3)+1 by ring, Finset.sum_range_succ, quadSum]
    simp only [t', lt_irrefl, ↓reduceIte, zero_mul, add_zero]
    exact Finset.sum_congr rfl fun j hj => by rw [ite_eq_left (Finset.mem_range.mp hj)]
  rw [← e] at h
  suffices H : ∀ j, t' j = 0 by
    intro j hj; have := H j; simpa only [t', hj, ↓reduceIte] using this
  have h1 := ends2_le (Nat.succ_pos m) t'
  rw [Nat.succ_eq_add_one, h, mul_zero] at h1
  unfold ends2 at h1
  have h2 : t' 2 = 0 := by nlinarith [sq_nonneg (t' 2), sq_nonneg (t' 1 + t' 2)]
  have h3 : t' 1 = 0 := by rw [h2] at h1; nlinarith [sq_nonneg (t' 1)]
  have h4 (k : ℕ) : coef (quadSum (m+1) t') k = 0 := by
    have k1 := cos_bessel (FrequencyRule.cont_memLp (quadSum_smooth (m+1) t').continuous) (k+1)
    rw [h] at k1
    have k2 := Finset.single_le_sum (f := fun k => coef (quadSum (m+1) t') k ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_self k))
    exact pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm (k2.trans k1) (sq_nonneg _))
  have h5 (k : ℕ) : t' (k+3) = 0 := by
    by_cases hk : k+1 ≤ m+1
    · have := quad_coef (m+1) t' (Nat.succ_pos k)
      rw [Nat.succ_eq_add_one, h4, ite_eq_left hk, h2, h3] at this
      simpa using this.symm
    · simp only [t']; exact ite_eq_right (by omega)
  have h6 : t' 0 = 0 := by
    have e : quadSum (m+1) t' = fun _ => t' 0 := by
      funext x; rw [quadSum_eq]; simp [h5, h2, h3]
    rw [e] at h
    simpa using h
  rintro (_ | _ | _ | k)
  exacts [h6, h3, h2, h5 k]

end OracleCount.SlopeSeries
