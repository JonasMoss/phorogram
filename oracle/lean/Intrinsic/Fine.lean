module

public import Intrinsic.Sobolev

open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.Intrinsic

/-- Replacing a line by its midpoint values (equivalently, its averages)
on the fine cells costs at most twice slope² times mesh² per unit length. -/
theorem midpoint_loss {f : ℝ → ℝ} (hf : Continuous f) (l v b : ℝ)
    (e : ℕ → ℝ) (q : ℕ) (he : StrictMono e)
    (ρ M : ℝ) (hm : |b| ≤ M) (hlen : ∀ j < q, e (j+1) - e j ≤ ρ) :
    (∑ j ∈ Finset.range q, ∫ x in e j..e (j+1),
      (f x - v - b*((e j + e (j+1))/2-l))^2) ≤
    2 * (∫ x in e 0..e q, (f x-v-b*(x-l))^2) + (e q-e 0)*(2*M^2*ρ^2) := by
  let F := fun x => (f x-v-b*(x-l))^2
  have hF : Continuous F := by unfold F; fun_prop
  have h := intervalIntegral.sum_integral_adjacent_intervals (a := e) (n := q)
    (μ := volume) (f := fun x => 2 * F x + 2*M^2*ρ^2)
    (fun _ _ => Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [intervalIntegral.integral_add ((hF.intervalIntegrable _ _).const_mul _)
    intervalIntegrable_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, smul_eq_mul] at h
  refine le_trans ?_ h.le
  apply Finset.sum_le_sum
  intro j hj
  apply intervalIntegral.integral_mono_on (he (Nat.lt_succ_self j)).le
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  intro x hx
  let y := (e j + e (j+1))/2
  have hw := hlen j (Finset.mem_range.mp hj)
  have hy : |x-y| ≤ ρ := by
    unfold y
    rw [abs_le]
    constructor <;> linarith [hx.1,hx.2]
  have hb := pow_le_pow_left₀ (abs_nonneg b) hm 2
  have hd := pow_le_pow_left₀ (abs_nonneg (x-y)) hy 2
  rw [sq_abs] at hb hd
  have hm' := mul_le_mul hb hd (sq_nonneg _) (sq_nonneg _)
  change (f x - v - b*(y-l))^2 ≤ 2*(f x-v-b*(x-l))^2 + _
  linarith only [hm', sq_nonneg (f x-v-b*(x-l) - b*(x-y))]

/-- Fine-cell affine comparator for the resolution score. Each row of e
subdivides its corresponding coarse block. -/
theorem fine_comparator {f g : ℝ → ℝ} (hf : Continuous f)
    (hg : MemLp g 2 (volume.restrict (Ioc 0 1)))
    (ftc : ∀ l x, 0 ≤ l → l ≤ x → x ≤ 1 → f x - f l = ∫ t in l..x, g t)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (u : ℝ → ℝ) (δ C : ℝ), 0 < δ ∧ 0 ≤ C ∧
      ∀ (a : ℕ → ℝ) (n : ℕ) (w : ℝ), a 0 = 0 → a n = 1 → StrictMono a →
      w < δ → (∀ i < n, a (i+1) - a i ≤ w) →
      ∀ (e : ℕ → ℕ → ℝ) (q : ℕ) (ρ : ℝ),
      (∀ i < n, e i 0 = a i) → (∀ i < n, e i q = a (i+1)) →
      (∀ i < n, StrictMono (e i)) → (∀ i < n, ∀ j < q, e i (j+1) - e i j ≤ ρ) →
      (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range q, ∫ x in e i j..e i (j+1),
        (f x - f (a i) - u (a i)*((e i j + e i (j+1))/2-a i))^2) ≤
          w^2 * ε + C * ρ^2 := by
  obtain ⟨u,δ,hu,hd,h⟩ := affine_little_o hf hg ftc (show 0 < ε/2 by positivity)
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (0:ℝ) 1) hu.continuousOn
  refine ⟨u,δ,2*M^2,hd,by positivity,?_⟩
  intro a n w ha hb hm hw hmesh e q ρ h₀ hq he hlen
  have H (i) (hi : i ∈ Finset.range n) := by
    have hin := Finset.mem_range.mp hi
    have hai : a i ∈ Icc (0:ℝ) 1 :=
      ⟨ha.symm.trans_le (hm.monotone (Nat.zero_le i)), (hm hin).le.trans_eq hb⟩
    have hm' := hM (a i) hai
    rw [Real.norm_eq_abs] at hm'
    have ht := midpoint_loss hf (a i) (f (a i)) _ (e i) q (he i hin) ρ M hm' (hlen i hin)
    rw [h₀ i hin,hq i hin] at ht
    exact ht
  refine (Finset.sum_le_sum H).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
    Finset.sum_range_sub, ha,hb]
  linarith only [h a n w ha hb hm hw hmesh]

end OracleCount.Intrinsic
