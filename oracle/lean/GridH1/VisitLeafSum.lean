module

public import Count.LeafSum
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Sums over the leaves of a stopping tree, with unequal weights

`leaf_sum` in `Count` bounds the sum over all choices of leaves when each window has a bounded
fourth moment. Here only the total of the fourth moments at each depth is bounded. This is needed
because a window in which the rare set has a large share has a large weight. -/

open MeasureTheory Real
noncomputable section
@[expose] public section
namespace OracleCount.GridH1

theorem leaf_weight_le {q u x : ℝ} (hq : 0 ≤ q) (hu : 0 < u) (hx : 0 ≤ x) (hqu : 1 ≤ q^4*u) :
    x/√u ≤ q*(1 + x^4/u) := by
  have hs : 0 < √u := sqrt_pos.2 hu
  have h4 : √u^4 = u^2 := by rw [show (4:ℕ) = 2*2 by decide, pow_mul, sq_sqrt hu.le]
  by_cases h : x ≤ q*√u
  · exact ((div_le_iff₀ hs).2 h).trans
      (le_mul_of_one_le_right hq (le_add_of_nonneg_right (by positivity)))
  have h3 := pow_le_pow_left₀ (by positivity) (le_of_not_ge h) 3
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hq)
  rw [← mul_div_assoc, div_le_div_iff₀ hs hu]
  calc _ ≤ x*u*(q^4*u) := le_mul_of_one_le_right (by positivity) hqu
    _ = (q*√u)^3*(q*x*√u) := by
      rw [show (q*√u)^3*(q*x*√u) = q^4*x*√u^4 by ring, h4]; ring
    _ ≤ x^3*(q*x*√u) := mul_le_mul_of_nonneg_right h3 (by positivity)
    _ = _ := by ring

theorem leaf_level_le {T d : ℝ} (hT : 0 ≤ T) (j : ℕ) {N : ℕ} (v : Fin N → ℝ) (h0 : ∀ i, 0 ≤ v i)
    (s : Finset (Fin N)) (hs : (s.card : ℝ) ≤ d) :
    (∑ i ∈ s, T/√((2:ℝ)^j)*v i) ≤ T*(9/10:ℝ)^j*(d + (∑ i, v i^4)/(2:ℝ)^j) := by
  have hq : 1 ≤ ((9/10:ℝ)^j)^4*(2:ℝ)^j := by
    rw [← pow_mul, mul_comm j, pow_mul, ← mul_pow]
    exact one_le_pow₀ (by norm_num)
  calc _ ≤ ∑ i ∈ s, T*(9/10:ℝ)^j*(1 + v i^4/(2:ℝ)^j) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [div_mul_eq_mul_div, mul_div_assoc, mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (leaf_weight_le (by positivity) (by positivity) (h0 i) hq) hT
    _ ≤ _ := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
        ← Finset.sum_div]
      refine mul_le_mul_of_nonneg_left (add_le_add hs ?_) (by positivity)
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => by
        positivity

/-- One integrable variable for every choice of at most D leaves per depth. -/
theorem leaf_sum_total {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T A M : ℝ} {m : ℕ} {B : ℕ → ℕ} {K : ∀ j, Fin (B j) → Ω → ℝ} {D : Ω → ℝ}
    (hT : 0 ≤ T) (h0 : ∀ j < m, ∀ i w, 0 ≤ K j i w)
    (hi : ∀ j < m, ∀ i, Integrable (fun w => K j i w^4) P)
    (h4 : ∀ j < m, (∑ i, ∫ w, K j i w^4 ∂P) ≤ M*T*2^j)
    (hd0 : ∀ w, 0 ≤ D w) (hdi : Integrable D P) (ha : (∫ w, D w ∂P) ≤ A*T)
    (hAM : 0 ≤ (A+M)*T) :
    ∃ U : Ω → ℝ, Integrable U P ∧ (∀ w, 0 ≤ U w) ∧ (∫ w, U w ∂P) ≤ 10*(A+M)*T^2 ∧
      ∀ w, ∀ s : ∀ j, Finset (Fin (B j)), (∀ j < m, ((s j).card : ℝ) ≤ D w) →
        (∑ j ∈ Finset.range m, ∑ i ∈ s j, T/√((2:ℝ)^j)*K j i w) ≤ U w := by
  let Y (j : ℕ) (w : Ω) := (∑ i, K j i w^4)/(2:ℝ)^j
  let Z (j : ℕ) (w : Ω) := T*(9/10:ℝ)^j*(D w + Y j w)
  have hy (j : ℕ) (hj : j < m) : Integrable (Y j) P :=
    (integrable_finsetSum Finset.univ (fun i _ => hi j hj i)).div_const _
  have hz (j : ℕ) (hj : j ∈ Finset.range m) : Integrable (Z j) P :=
    (hdi.add (hy j (Finset.mem_range.mp hj))).const_mul _
  have hY (j : ℕ) (hj : j < m) : (∫ w, Y j w ∂P) ≤ M*T := by
    unfold Y
    rw [integral_div, integral_finsetSum _ (fun i _ => hi j hj i)]
    exact (div_le_iff₀ (by positivity)).mpr (h4 j hj)
  refine ⟨fun w => ∑ j ∈ Finset.range m, Z j w, integrable_finsetSum _ hz, fun w => ?_, ?_, ?_⟩
  · refine Finset.sum_nonneg fun j _ => ?_
    have h1 := hd0 w
    have h2 : 0 ≤ Y j w := div_nonneg (Finset.sum_nonneg fun i _ => by positivity) (by positivity)
    positivity
  · have hgeo : (∑ j ∈ Finset.range m, (9/10:ℝ)^j) ≤ 10 := by
      linarith only [geom_sum_mul (9/10:ℝ) m, show (0:ℝ) ≤ (9/10:ℝ)^m by positivity]
    rw [integral_finsetSum _ hz]
    calc _ ≤ ∑ j ∈ Finset.range m, T*(9/10:ℝ)^j*((A+M)*T) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hj' := Finset.mem_range.mp hj
          unfold Z
          rw [integral_const_mul, integral_add hdi (hy j hj')]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          linarith [hY j hj']
      _ = (∑ j ∈ Finset.range m, (9/10:ℝ)^j)*(T*((A+M)*T)) := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ 10*(T*((A+M)*T)) := mul_le_mul_of_nonneg_right hgeo (mul_nonneg hT hAM)
      _ = _ := by ring
  · intro w s hs
    refine Finset.sum_le_sum fun j hj => ?_
    have hj' := Finset.mem_range.mp hj
    exact leaf_level_le hT j (fun i => K j i w) (fun i => h0 j hj' i w) (s j) (hs j hj')

/-- Weights x^p with p ≤ 1 and shares x_i of mean at most μ. -/
theorem share_power {p μ : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (hμ : 0 < μ) {N : ℕ} (x : Fin N → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hs : ∑ i, x i ≤ N*μ) : ∑ i, x i^p ≤ 2*N*μ^p := by
  have h (i) : x i^p ≤ μ^p*(1 + x i/μ) := by
    have h1 : x i^p = μ^p*(x i/μ)^p := by
      rw [← mul_rpow hμ.le (div_nonneg (hx i) hμ.le), mul_div_cancel₀ _ hμ.ne']
    rw [h1]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h2 := div_nonneg (hx i) hμ.le
    rcases le_total (x i/μ) 1 with h3 | h3
    · linarith [rpow_le_one h2 h3 hp]
    · have := rpow_le_rpow_of_exponent_le h3 hp1
      rw [rpow_one] at this; linarith
  refine (Finset.sum_le_sum fun i _ => h i).trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_div]
  have h2 : (∑ i, x i)/μ ≤ N := by rw [div_le_iff₀ hμ]; exact hs
  have h3 : 0 ≤ μ^p := by positivity
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  nlinarith

end OracleCount.GridH1
