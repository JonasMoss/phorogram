module

public import RegularSecond.Basic

/-! # Why 1/4 (Q3)

A unit piece with mass p, squared norm x² and slope energy a² has x³ ≤ C p² a. Few large pieces are
bounded one by one and the many small ones together. Both bounds cost s^{1/6} for s free choices. -/

open MeasureTheory Set Real
open scoped BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond

variable {ι : Type*}

/-- The large pieces: at most s of them. -/
theorem top_sum {T : Finset ι} {x : ι → ℝ} {s : ℝ} (hx : ∀ i, 0 ≤ x i) (hT : (T.card : ℝ) ≤ s) :
    ∑ i ∈ T, x i ≤ s ^ (1/6 : ℝ) * (∑ i ∈ T, x i ^ (6/5 : ℝ)) ^ (5/6 : ℝ) := by
  have h := inner_le_Lp_mul_Lq_of_nonneg T (p := 6) (q := 6/5) (f := fun _ => (1:ℝ)) (g := x)
    (by constructor <;> norm_num) (fun _ _ => zero_le_one) (fun i _ => hx i)
  simp only [one_mul, one_rpow, Finset.sum_const, nsmul_eq_mul, mul_one] at h
  refine h.trans ?_
  norm_num
  exact mul_le_mul_of_nonneg_right (rpow_le_rpow (Nat.cast_nonneg _) hT (by norm_num))
    (rpow_nonneg (Finset.sum_nonneg fun i _ => rpow_nonneg (hx i) _) _)

/-- The small pieces: each is below the average of s larger ones. -/
theorem rest_sum {T R : Finset ι} {x : ι → ℝ} {s N : ℝ} (hx : ∀ i, 0 ≤ x i) (hs : 0 < s)
    (hT : s ≤ T.card) (hlt : ∀ i ∈ R, ∀ j ∈ T, x i ≤ x j) (hN : 0 ≤ N)
    (h1 : ∑ i ∈ T, x i ^ (6/5 : ℝ) ≤ N ^ (6/5 : ℝ))
    (h2 : ∑ i ∈ R, x i ^ (6/5 : ℝ) ≤ N ^ (6/5 : ℝ)) :
    ∑ i ∈ R, x i ^ 2 ≤ (s ^ (-(1/3) : ℝ) * N) ^ 2 := by
  have key : ∀ i ∈ R, x i ≤ s ^ (-(5/6) : ℝ) * N := fun i hi => by
    have h3 : s * x i ^ (6/5 : ℝ) ≤ N ^ (6/5 : ℝ) := by
      refine le_trans ?_ h1
      calc s * x i ^ (6/5 : ℝ) ≤ T.card * x i ^ (6/5 : ℝ) := by
            have := hx i
            gcongr
        _ = ∑ _j ∈ T, x i ^ (6/5 : ℝ) := by simp
        _ ≤ _ := Finset.sum_le_sum fun j hj =>
            rpow_le_rpow (hx i) (hlt i hi j hj) (by norm_num)
    have h4 : (s * x i ^ (6/5 : ℝ)) ^ (5/6 : ℝ) ≤ (N ^ (6/5 : ℝ)) ^ (5/6 : ℝ) := by
      have := rpow_nonneg (hx i) (6/5)
      gcongr
    rw [mul_rpow hs.le (rpow_nonneg (hx i) _), ← rpow_mul (hx i), ← rpow_mul hN] at h4
    norm_num at h4
    calc x i = s ^ (-(5/6) : ℝ) * (s ^ (5/6 : ℝ) * x i) := by
          rw [← mul_assoc, ← rpow_add hs]; norm_num
      _ ≤ _ := by gcongr
  set K := s ^ (-(5/6) : ℝ) * N
  have hK : 0 ≤ K := by positivity
  calc ∑ i ∈ R, x i ^ 2 ≤ ∑ i ∈ R, K ^ (4/5 : ℝ) * x i ^ (6/5 : ℝ) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have : x i ^ 2 = x i ^ (4/5 : ℝ) * x i ^ (6/5 : ℝ) := by
          rw [← rpow_add_of_nonneg (hx i) (by norm_num) (by norm_num), ← rpow_natCast]
          norm_num
        rw [this]
        have h5 := rpow_nonneg (hx i) (6/5)
        have h6 := hx i
        have h7 := key i hi
        gcongr
    _ ≤ K ^ (4/5 : ℝ) * N ^ (6/5 : ℝ) := by rw [← Finset.mul_sum]; gcongr
    _ = _ := by
        have h8 : (0:ℝ) ≤ s ^ (-(5/6) : ℝ) := by positivity
        rw [mul_rpow h8 hN, mul_assoc, ← rpow_add_of_nonneg hN (by norm_num) (by norm_num),
          ← rpow_mul hs.le, mul_pow, ← rpow_natCast (s ^ (-(1/3) : ℝ)), ← rpow_mul hs.le,
          ← rpow_natCast N]
        norm_num

/-- Mass and slope energy bound the ℓ^{6/5} norm of the pieces. -/
theorem holder_pieces {S : Finset ι} {x p a : ι → ℝ} {C : ℝ} (hx : ∀ i, 0 ≤ x i)
    (hp : ∀ i, 0 ≤ p i) (ha : ∀ i, 0 ≤ a i) (hC : 0 ≤ C)
    (h : ∀ i ∈ S, x i ^ 3 ≤ C * p i ^ 2 * a i) :
    ∑ i ∈ S, x i ^ (6/5 : ℝ) ≤
      C ^ (2/5 : ℝ) * ((∑ i ∈ S, p i) ^ (4/5 : ℝ) * (∑ i ∈ S, a i ^ 2) ^ (1/5 : ℝ)) := by
  have h1 : ∀ i ∈ S, x i ^ (6/5 : ℝ) ≤
      C ^ (2/5 : ℝ) * (p i ^ (4/5 : ℝ) * a i ^ (2/5 : ℝ)) := fun i hi => by
    have h2 := rpow_le_rpow (pow_nonneg (hx i) 3) (h i hi) (z := (2/5 : ℝ)) (by norm_num)
    rw [mul_rpow (mul_nonneg hC (sq_nonneg _)) (ha i), mul_rpow hC (sq_nonneg _),
      ← rpow_natCast, ← rpow_natCast, ← rpow_mul (hx i), ← rpow_mul (hp i)] at h2
    norm_num at h2
    norm_num
    linarith
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h3 := inner_le_Lp_mul_Lq_of_nonneg S (p := 5/4) (q := 5) (f := fun i => p i ^ (4/5 : ℝ))
    (g := fun i => a i ^ (2/5 : ℝ)) (by constructor <;> norm_num)
    (fun i _ => rpow_nonneg (hp i) _) (fun i _ => rpow_nonneg (ha i) _)
  have e1 (i : ι) : (p i ^ (4/5 : ℝ)) ^ (5/4 : ℝ) = p i := by
    rw [← rpow_mul (hp i)]; norm_num
  have e2 (i : ι) : (a i ^ (2/5 : ℝ)) ^ (5 : ℝ) = a i ^ 2 := by
    rw [← rpow_mul (ha i), ← rpow_natCast]; norm_num
  simp only [e1, e2] at h3
  norm_num at h3 ⊢
  exact h3

end OracleCount.RegularSecond
