module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

/-! Summing over dyadic levels without measurability or independence
assumptions on the selections. -/

open MeasureTheory Real

noncomputable section
@[expose] public section
namespace OracleCount

private lemma leaf_weight {q u x : ℝ} (hq : 0 ≤ q) (hu : 0 < u)
    (hx : 0 ≤ x) (hqu : 1 ≤ q^4*u) :
    x / √u ≤ q * (1 + x^4 / u) := by
  by_cases h : x ≤ q * √u
  · exact ((div_le_iff₀ (sqrt_pos.2 hu)).2 h).trans
      (le_mul_of_one_le_right hq (le_add_of_nonneg_right (by positivity)))
  have h₃ := pow_le_pow_left₀ (by positivity) (le_of_not_ge h) 3
  have h₄ : √u ^ 4 = u ^ 2 := by rw [show (4:ℕ) = 2*2 by decide, pow_mul, sq_sqrt hu.le]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hq)
  rw [← mul_div_assoc, div_le_div_iff₀ (sqrt_pos.2 hu) hu]
  calc
    _ ≤ x * u * (q^4 * u) := le_mul_of_one_le_right (by positivity) hqu
    _ = (q * √u)^3 * (q*x*√u) := by
      rw [show (q * √u)^3 * (q*x*√u) = q^4 * x * √u^4 by ring, h₄]
      ring
    _ ≤ x^3 * (q*x*√u) := mul_le_mul_of_nonneg_right h₃ (by positivity)
    _ = _ := by ring

private lemma leaf_level {T d : ℝ} (hT : 0 ≤ T) (j : ℕ) {N : ℕ}
    (v : Fin N → ℝ) (h0 : ∀ i, 0 ≤ v i)
    (s : Finset (Fin N)) (hs : (s.card : ℝ) ≤ d) :
    (∑ i ∈ s, T / √((2:ℝ)^j) * v i) ≤
      T * (9/10:ℝ)^j * (d + (∑ i, v i ^ 4) / (2:ℝ)^j) := by
  have hq : 1 ≤ ((9/10:ℝ)^j)^4 * (2:ℝ)^j := by
    rw [← pow_mul, mul_comm j, pow_mul, ← mul_pow]
    exact one_le_pow₀ (by norm_num)
  calc
    _ ≤ ∑ i ∈ s, T * (9/10:ℝ)^j * (1 + v i ^ 4 / (2:ℝ)^j) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [div_mul_eq_mul_div, mul_div_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_left (leaf_weight (by positivity) (by positivity) (h0 i) hq) hT
    _ ≤ _ := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
        ← Finset.sum_div]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine add_le_add hs (div_le_div_of_nonneg_right ?_ (by positivity))
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => by positivity

/-- Fourth moments and a bound on the expected selection budget suffice
for a single integrable majorant valid for every choice of leaves. -/
theorem leaf_sum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T A M : ℝ} {m : ℕ} {B : ℕ → ℕ}
    {K : ∀ j, Fin (B j) → Ω → ℝ} {D : Ω → ℝ}
    (hT : 1 ≤ T) (hM : 0 ≤ M) (hB : ∀ j < m, (B j : ℝ) ≤ 2*T*2^j)
    (hm : ∀ j < m, ∀ i, Measurable (K j i))
    (h0 : ∀ j < m, ∀ i w, 0 ≤ K j i w)
    (hi : ∀ j < m, ∀ i, Integrable (fun w => K j i w ^ 4) P)
    (h4 : ∀ j < m, ∀ i, (∫ w, K j i w ^ 4 ∂P) ≤ M)
    (hd : Measurable D) (hd0 : ∀ w, 0 ≤ D w) (hdi : Integrable D P)
    (ha : (∫ w, D w ∂P) ≤ A*T) :
    ∃ U : Ω → ℝ, Measurable U ∧ Integrable U P ∧
      (∫ w, U w ∂P) ≤ (10*A + 20*M) * T^2 ∧
      ∀ w, ∀ s : ∀ j, Finset (Fin (B j)), (∀ j < m, ((s j).card : ℝ) ≤ D w) →
        (∑ j ∈ Finset.range m, ∑ i ∈ s j, T / √((2:ℝ)^j) * K j i w) ≤ U w := by
  have ht := zero_le_one.trans hT
  let Y (j : ℕ) (w : Ω) := (∑ i, K j i w ^ 4) / (2:ℝ)^j
  let Z (j : ℕ) (w : Ω) := T * (9/10:ℝ)^j * (D w + Y j w)
  have hy (j : ℕ) (hj : j < m) : Integrable (Y j) P :=
    (integrable_finsetSum Finset.univ (fun i _ => hi j hj i)).div_const _
  have hz (j : ℕ) (hj : j ∈ Finset.range m) : Integrable (Z j) P :=
    (hdi.add (hy j (Finset.mem_range.mp hj))).const_mul _
  have hY (j : ℕ) (hj : j < m) : (∫ w, Y j w ∂P) ≤ 2*T*M := by
    unfold Y
    rw [integral_div, integral_finsetSum _ (fun i _ => hi j hj i)]
    apply (div_le_iff₀ (by positivity : (0:ℝ) < 2^j)).mpr
    calc
      _ ≤ ∑ _ : Fin (B j), M := Finset.sum_le_sum fun i _ => h4 j hj i
      _ = (B j:ℝ) * M := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ (2*T*2^j) * M := mul_le_mul_of_nonneg_right (hB j hj) hM
      _ = _ := by ring
  refine ⟨fun w => ∑ j ∈ Finset.range m, Z j w, ?_, integrable_finsetSum _ hz, ?_, ?_⟩
  · refine Finset.measurable_fun_sum _ fun j hj => ?_
    have hYm : Measurable (Y j) := (Finset.measurable_fun_sum Finset.univ
      (fun i _ => (hm j (Finset.mem_range.mp hj) i).pow_const 4)).div_const _
    exact measurable_const.mul (hd.add hYm)
  · have hgeo : (∑ j ∈ Finset.range m, (9/10:ℝ)^j) ≤ 10 := by
      linarith only [geom_sum_mul (9/10:ℝ) m, show (0:ℝ) ≤ (9/10:ℝ)^m by positivity]
    have hat : 0 ≤ A*T := (integral_nonneg hd0).trans ha
    rw [integral_finsetSum _ hz]
    calc
      _ ≤ ∑ j ∈ Finset.range m, T * (9/10:ℝ)^j * (A*T + 2*T*M) := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hj' := Finset.mem_range.mp hj
        unfold Z
        rw [integral_const_mul, integral_add hdi (hy j hj')]
        exact mul_le_mul_of_nonneg_left (add_le_add ha (hY j hj')) (by positivity)
      _ = T * (∑ j ∈ Finset.range m, (9/10:ℝ)^j) * (A*T + 2*T*M) := by
        rw [Finset.mul_sum, Finset.sum_mul]
      _ ≤ T * 10 * (A*T + 2*T*M) := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hgeo ht) (add_nonneg hat (by positivity))
      _ = _ := by ring
  · intro w s hs
    refine Finset.sum_le_sum fun j hj => ?_
    have hj' := Finset.mem_range.mp hj
    exact leaf_level ht j (fun i => K j i w) (fun i => h0 j hj' i w) (s j) (hs j hj')

end OracleCount
