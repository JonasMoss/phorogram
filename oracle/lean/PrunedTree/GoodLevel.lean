import PrunedTree.GoodMass

/-! # One level

`few_big` and `small_square`: how many coefficients are large, and the sum of the squares of the others. `price_level`:
the price of a set of intervals of one level. `expo`: the exponents at the two ends of the middle levels. -/

open MeasureTheory Finset
noncomputable section
namespace OracleCount.PrunedTree.Good

variable {f : ℝ → ℝ} {α b p D : ℝ} {m : ℕ}

theorem few_big {R : Finset ℕ} {c : ℕ → ℝ} {A N : ℝ} (hA : 0 < A) (hN : 0 < N) (hp : 0 < p)
    (h : ∑ k ∈ R, |c k|^p ≤ A^p) : (#{k ∈ R | A * N^(-(1/p)) < |c k|} : ℝ) ≤ N := by
  have h1 : (#{k ∈ R | A * N^(-(1/p)) < |c k|} : ℝ) * (A^p * N⁻¹) ≤ A^p := by
    calc _ = ∑ k ∈ R with A * N^(-(1/p)) < |c k|, (A * N^(-(1/p)))^p := by
          rw [sum_const, nsmul_eq_mul, Real.mul_rpow hA.le (by positivity), ← Real.rpow_mul hN.le,
            show -(1/p)*p = -1 by field_simp, Real.rpow_neg_one]
      _ ≤ ∑ k ∈ R with A * N^(-(1/p)) < |c k|, |c k|^p := sum_le_sum fun k hk =>
          Real.rpow_le_rpow (by positivity) (mem_filter.mp hk).2.le hp.le
      _ ≤ _ := (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity).trans h
  have h2 : 0 < A^p := by positivity
  rw [← mul_assoc, mul_right_comm, mul_le_iff_le_one_left h2, ← div_eq_mul_inv, div_le_one hN] at h1
  exact h1

theorem small_square {R : Finset ℕ} {c : ℕ → ℝ} {A t : ℝ} (ht : 0 ≤ t) (hp : 0 < p) (hp2 : p ≤ 2)
    (h : ∑ k ∈ R, |c k|^p ≤ A^p) : ∑ k ∈ R with ¬ t < |c k|, c k ^ 2 ≤ A^p * t^(2-p) := by
  calc _ ≤ ∑ k ∈ R with ¬ t < |c k|, |c k|^p * t^(2-p) := sum_le_sum fun k hk => by
        rw [← sq_abs, ← Real.rpow_two]
        exact rpow_le_mul (abs_nonneg _) (not_lt.mp (mem_filter.mp hk).2) hp hp2
    _ = (∑ k ∈ R with ¬ t < |c k|, |c k|^p) * t^(2-p) := by rw [sum_mul]
    _ ≤ _ := by
        gcongr
        exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity).trans h

theorem level_le {A : ℝ} {j : ℕ} (hA : 0 ≤ A) (hp : 0 < p) (hp2 : p ≤ 2)
    (h : ∑ k ∈ range (2^j), |coef f (j,k)|^p ≤ A^p) : level f j ≤ A^2 := by
  have h1 := small_square hA hp hp2 h
  rw [← Real.rpow_add_of_nonneg hA hp.le (by linarith), add_sub_cancel, Real.rpow_two] at h1
  rw [level]
  refine le_of_eq_of_le (sum_congr (filter_true_of_mem fun k hk => ?_).symm fun _ _ => rfl) h1
  refine not_lt.mpr ((Real.rpow_le_rpow_iff (abs_nonneg _) hA hp).mp (le_trans ?_ h))
  exact single_le_sum (f := fun k => |coef f (j,k)|^p) (fun _ _ => by positivity) hk

theorem price_level (hf : IntegrableOn f (Set.Ioc 0 1)) (h1 : ∫ x in (0:ℝ)..1, f x = 1) (hp : 0 < p) (hp2 : p ≤ 2)
    (hb : 0 < b) (hb1 : b < 1/2) (hD : 1 ≤ D) (h : Small f p (1/2-b) D m) {j n : ℕ} {S : Finset ℕ}
    (hS : S ⊆ range (2^j)) {G N s : ℝ} (hG : 1 ≤ G) (hN : 0 < N) (hc : (#S:ℝ) ≤ G * N) (hs : Real.log n / n = s)
    (hs0 : 0 < s) : ∑ k ∈ S, price f n (j,k) ≤
      D * ((j:ℝ)+1)^(m+1) * G * (s * (2:ℝ)^(j*b) * N^(1-b) + s^2 * 2^j * N) := by
  have hm := mass_set hf h1 hp hp2 hb hb1 hD h j S hS
  have e1 : ∑ k ∈ S, price f n (j,k) = 2^j * s * ∑ k ∈ S, mass f (j,k) + 2^j * s^2 * #S := by
    rw [mul_sum, card_eq_sum_ones, Nat.cast_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [price, ← hs]; push_cast; ring
  have e2 : (2:ℝ)^j * (2:ℝ)^(-(j*(1-b))) = (2:ℝ)^(j*b) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add (by norm_num)]; congr 1; ring
  have h3 : (#S:ℝ)^(1-b) ≤ G * N^(1-b) := by
    calc _ ≤ (G*N)^(1-b) := Real.rpow_le_rpow (by positivity) hc (by linarith)
      _ = G^(1-b) * N^(1-b) := Real.mul_rpow (by positivity) hN.le
      _ ≤ _ := by
          gcongr
          exact (Real.rpow_le_rpow_of_exponent_le hG (by linarith)).trans_eq (Real.rpow_one G)
  have hE : 1 ≤ D * ((j:ℝ)+1)^(m+1) := one_le_mul_of_one_le_of_one_le hD (one_le_pow₀ (by simp))
  set E := D * ((j:ℝ)+1)^(m+1)
  rw [e1]
  calc _ ≤ 2^j * s * (E * (2:ℝ)^(-(j*(1-b))) * (G * N^(1-b))) + 2^j * s^2 * (1 * (G * N)) := by
        rw [one_mul]
        gcongr
        exact hm.trans (by gcongr)
    _ ≤ 2^j * s * (E * (2:ℝ)^(-(j*(1-b))) * (G * N^(1-b))) + 2^j * s^2 * (E * (G * N)) := by gcongr
    _ = _ := by rw [← e2]; ring

/-- The exponent of the class. -/
def rate (α b : ℝ) : ℝ := min (2*α/(2*α+1)) ((1-2*b)/(1-b))

theorem rate_nonneg (hα : 0 < α) (hb : 0 < b) (hb1 : b < 1/2) : 0 ≤ rate α b :=
  le_min (by positivity) (div_nonneg (by linarith) (by linarith))

theorem rate_le_one (hb : 0 < b) (hb1 : b < 1/2) : rate α b ≤ 1 :=
  (min_le_right _ _).trans ((div_le_one (by linarith)).mpr (by linarith))

theorem expo {x : ℝ} (hα : 0 < α) (hb : 0 < b) (hb1 : b < 1/2) (h0 : 1/(2*α+1) ≤ x) (h1 : x ≤ 1/(1-b)) :
    0 ≤ (1-x*(1-b))/(2*α+b) ∧ rate α b ≤ 1 - x*b - (1-x*(1-b))/(2*α+b)*(1-b) := by
  have h3 : 0 < 1-b := by linarith
  have h4 : 0 < 2*α+1 := by linarith
  have h5 : 0 < 2*α+b := by linarith
  have a0 : 0 ≤ x*(2*α+1) - 1 := by rw [div_le_iff₀ h4] at h0; linarith
  have a1 : 0 ≤ 1 - x*(1-b) := by rw [le_div_iff₀ h3] at h1; linarith
  refine ⟨by positivity, ?_⟩
  have r1 := min_le_left (2*α/(2*α+1)) ((1-2*b)/(1-b))
  have r2 := min_le_right (2*α/(2*α+1)) ((1-2*b)/(1-b))
  rw [← rate] at r1 r2
  have e : 1 - x*b - (1-x*(1-b))/(2*α+b)*(1-b) =
      ((1-x*(1-b)) * (2*α+1) / (2*α+b)) * (2*α/(2*α+1)) +
      ((x*(2*α+1)-1) * (1-b) / (2*α+b)) * ((1-2*b)/(1-b)) := by field_simp; ring
  have e2 : (1-x*(1-b)) * (2*α+1) / (2*α+b) + (x*(2*α+1)-1) * (1-b) / (2*α+b) = 1 := by field_simp; ring
  rw [e]
  calc rate α b = ((1-x*(1-b)) * (2*α+1) / (2*α+b)) * rate α b + ((x*(2*α+1)-1) * (1-b) / (2*α+b)) * rate α b := by
        rw [← add_mul, e2, one_mul]
    _ ≤ _ := by gcongr

end OracleCount.PrunedTree.Good
