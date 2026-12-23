module

public import Intrinsic.Kernel

open Finset
noncomputable section
@[expose] public section
namespace OracleCount.Intrinsic.CellLaw

variable {α ι : Type*} [Fintype α] [Fintype ι] (P : CellLaw α) {n : ℕ}

/-- Transfer a quadratic bound with respect to cell lengths to the sampling law. -/
theorem weighted_sq {w M : ℝ} (hM : 0 ≤ M) (hp : ∀ a, P.p a ≤ M*w)
    (f : α → ℝ) {V : ℝ} (hv : w * ∑ a, f a ^ 2 ≤ V) :
    P.avg (fun a => f a ^ 2) ≤ M*V := by
  refine le_trans (sum_le_sum fun a _ => mul_le_mul_of_nonneg_right (hp a)
    (sq_nonneg (f a))) ?_
  rw [← mul_sum, mul_assoc]
  exact mul_le_mul_of_nonneg_left hv hM

/-- The raw score comparison specialized to a fine-cell projector.
Only deterministic quadratic bounds on the rows and on the reference
residual are needed. The penalty corresponds to two parameters per block. -/
theorem grid_selection (hn : 2 ≤ n) {w M : ℝ} (hM : 0 ≤ M)
    (hp : ∀ a, P.p a ≤ M*w)
    (A : ι → α → α → ℝ) (hs : ∀ i a b, A i a b = A i b a)
    (F : α → ℝ) (energy : ℝ) (bias k : ι → ℝ)
    (hk : ∀ i, 0 ≤ k i) (hb : ∀ i, 0 < bias i)
    (he : ∀ i, bias i ^ 2 = energy - P.avg (P.row (A i)))
    (s : (Fin n → α) → ι) (j : ι)
    (hmin : ∀ x, 2*k (s x)/n - ordered (A (s x)) x ≤ 2*k j/n - ordered (A j) x)
    (hv : ∀ i, w * ∑ a, (F a - P.row (A i) a)^2 ≤ bias i ^ 2)
    (hpair : ∀ i a, w * ∑ b, A i a b ^ 2 ≤ 4*k i)
    {t : ℝ} (ht : 0 < t) :
    P.expect (fun x => bias (s x) ^ 2 + 2*k (s x)/n) ≤
      3 * (bias j ^ 2 + 2*k j/n) + 8 * (Fintype.card ι * (M/n)) +
        4 * (t + 1/t * ∑ i, 2 * (M*(4*k i)) / ((n:ℝ)-1)^2) := by
  refine P.raw_selection hn A hs F energy bias (fun i => 2*k i/n)
    (fun i => by have := hk i; positivity) hb he s j hmin
    (fun i => P.weighted_sq hM hp (fun a => F a - P.row (A i) a) (hv i))
    (fun i => M*(4*k i)) (fun i => by have := hk i; positivity) ?_ ht
  intro i
  apply le_trans _ (P.avg_const _).le
  exact P.avg_mono fun a => P.weighted_sq hM hp (A i a) (hpair i a)

/-- A selector with small mean penalized loss controls both mandatory
dimension and squared angle. Here D² ≤ 4Kk and angle² ≤ 4k/K come from
rounding the square-root rule to dyadic scales. -/
theorem selected_geometry (hn : 0 < n) {K : ℝ} (hK : 0 < K)
    (k b D angle : (Fin n → α) → ℝ)
    (hd : ∀ x, D x ^ 2 ≤ 4*K*k x) (ha : ∀ x, angle x ^ 2 ≤ 4*k x/K) :
    (P.expect D / K)^2 + P.expect (fun x => angle x ^ 2) ≤
      (4*n/K) * P.expect (fun x => b x ^ 2 + 2*k x/n) := by
  have hmean : P.expect D ^ 2 ≤ P.expect (fun x => D x ^ 2) := by
    have h := P.expect_mono (n := n) (F := fun _ => (P.expect D)^2)
      (G := fun x => D x ^ 2 + (-2 * P.expect D) * D x + 2 * (P.expect D)^2)
      (fun x => by nlinarith [sq_nonneg (D x-P.expect D)])
    rw [expect_const, expect_add, expect_add, expect_const, expect_mul] at h
    nlinarith
  rw [div_pow, div_eq_inv_mul]
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_left hmean (by positivity)) le_rfl) ?_
  rw [← expect_mul, ← expect_add, ← expect_mul]
  apply expect_mono
  intro x
  have h₁ : (K^2)⁻¹ * D x ^ 2 ≤ 4*k x/K := by
    field_simp
    linarith [hd x]
  apply le_trans (add_le_add h₁ (ha x))
  field_simp
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sq_nonneg (b x))]

end OracleCount.Intrinsic.CellLaw
