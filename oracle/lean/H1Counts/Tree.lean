module

public import Count.Stopping
public import Mathlib.Analysis.Real.Sqrt

/-! Sums over a dyadic tree with weights that grow along every branch. This
replaces a lower bound on the density in the upper bound for the counts. -/

open Set Real OracleCount.Dyadic
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount

/-- Cost of a cell with relative level r. -/
def H1Counts.phi (r : ℝ) : ℝ := if r < 1 then r else 1/√r

open H1Counts (phi)

/-- Potential for telescoping. -/
def Phi (r : ℝ) : ℝ := if r < 1 then 12-4*r else 7/√r

theorem phi_nonneg {r : ℝ} (hr : 0 ≤ r) : 0 ≤ phi r := by
  unfold phi; split_ifs <;> positivity

theorem Phi_nonneg (r : ℝ) : 0 ≤ Phi r := by
  unfold Phi; split_ifs
  · linarith
  · positivity

theorem Phi_le {r : ℝ} (hr : 0 ≤ r) : Phi r ≤ 12 := by
  unfold Phi; split_ifs with h
  · linarith
  · push Not at h
    have h1 := one_le_sqrt.mpr h
    rw [div_le_iff₀ (by linarith)]; linarith

theorem Phi_anti {r s : ℝ} (h : r ≤ s) : Phi s ≤ Phi r := by
  unfold Phi
  by_cases h1 : s < 1
  · rw [ite_eq_left h1, ite_eq_left (h.trans_lt h1)]; linarith
  · rw [ite_eq_right h1]
    push Not at h1
    have h2 := one_le_sqrt.mpr h1
    by_cases h3 : r < 1
    · rw [ite_eq_left h3, div_le_iff₀ (by linarith)]; nlinarith
    · rw [ite_eq_right h3]
      push Not at h3
      have h4 := one_le_sqrt.mpr h3
      exact div_le_div_of_nonneg_left (by norm_num) (by linarith) (sqrt_le_sqrt h)

theorem phi_step {r : ℝ} (hr : 0 ≤ r) : phi r ≤ Phi r - Phi (√2*r) := by
  have h2 : (1.41:ℝ) ≤ √2 := le_sqrt_of_sq_le (by norm_num)
  have h2' : √2 ≤ 1.42 := sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  unfold phi Phi
  by_cases h1 : r < 1
  · rw [ite_eq_left h1, ite_eq_left h1]
    by_cases h3 : √2*r < 1
    · rw [ite_eq_left h3]; nlinarith
    · rw [ite_eq_right h3]
      push Not at h3
      have h4 := one_le_sqrt.mpr h3
      have : 7/√(√2*r) ≤ 7 := by rw [div_le_iff₀ (by linarith)]; linarith
      linarith
  · push Not at h1
    have h3 : ¬ √2*r < 1 := by nlinarith
    rw [ite_eq_right h1.not_gt, ite_eq_right h1.not_gt, ite_eq_right h3, sqrt_mul (by positivity)]
    have h4 : (7:ℝ)/6 ≤ √(√2) := le_sqrt_of_sq_le (by norm_num at h2 ⊢; linarith)
    have h5 := one_le_sqrt.mpr h1
    have h6 : 7/(√(√2)*√r) ≤ 6/√r := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have h7 : 7/√r - 6/√r = 1/√r := by rw [← sub_div]; norm_num
    linarith

theorem sum_pairs (a : ℕ → ℝ) (N : ℕ) :
    ∑ k ∈ Finset.range (2*N), a k = ∑ k ∈ Finset.range N, (a (2*k) + a (2*k+1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2*(N+1) = 2*N+1+1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ]; ring

/-- The sum over all levels is at most twelve times the total mass. -/
theorem tree_sum {m a : ℕ → ℕ → ℝ} (hm : ∀ e k, 0 ≤ m e k) (ha : ∀ e k, 0 ≤ a e k)
    (hs : ∀ e k, m e k = m (e+1) (2*k) + m (e+1) (2*k+1))
    (h0 : ∀ e k, k < 2^e → a e k ≤ a (e+1) (2*k)) (h1 : ∀ e k, k < 2^e → a e k ≤ a (e+1) (2*k+1)) (d J : ℕ) :
    ∑ j ∈ Finset.range J, ∑ k ∈ Finset.range (2^(d+j)),
      phi (a (d+j) k * √((2:ℝ)^j)) * m (d+j) k ≤ 12*∑ k ∈ Finset.range (2^d), m d k := by
  let S (j : ℕ) := ∑ k ∈ Finset.range (2^(d+j)), Phi (a (d+j) k * √((2:ℝ)^j)) * m (d+j) k
  have hstep (j : ℕ) : ∑ k ∈ Finset.range (2^(d+j)),
      phi (a (d+j) k * √((2:ℝ)^j)) * m (d+j) k ≤ S j - S (j+1) := by
    have h2 : √((2:ℝ)^(j+1)) = √2*√((2:ℝ)^j) := by
      rw [pow_succ', sqrt_mul (by norm_num)]
    have h3 : S (j+1) ≤ ∑ k ∈ Finset.range (2^(d+j)),
        Phi (√2*(a (d+j) k * √((2:ℝ)^j))) * m (d+j) k := by
      change ∑ k ∈ Finset.range (2^(d+j+1)), _ ≤ _
      rw [pow_succ', sum_pairs]
      refine Finset.sum_le_sum fun k hk => ?_
      have hk := Finset.mem_range.mp hk
      rw [hs (d+j) k, mul_add]
      have g (i : ℕ) (hi : a (d+j) k ≤ a (d+j+1) i) :
          Phi (a (d+(j+1)) i * √((2:ℝ)^(j+1))) * m (d+(j+1)) i ≤
            Phi (√2*(a (d+j) k * √((2:ℝ)^j))) * m (d+j+1) i := by
        refine mul_le_mul_of_nonneg_right (Phi_anti ?_) (hm _ _)
        rw [h2]
        have := mul_le_mul_of_nonneg_right hi (by positivity : 0 ≤ √2*√((2:ℝ)^j))
        change _ ≤ a (d+j+1) i * _
        linarith
      exact add_le_add (g _ (h0 _ _ hk)) (g _ (h1 _ _ hk))
    refine le_trans ?_ (sub_le_sub_left h3 _)
    unfold S
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [← sub_mul]
    have := ha (d+j) k
    exact mul_le_mul_of_nonneg_right (phi_step (by positivity)) (hm _ _)
  refine (Finset.sum_le_sum fun j _ => hstep j).trans ?_
  rw [Finset.sum_range_sub']
  have h4 : 0 ≤ S J := Finset.sum_nonneg fun k _ => mul_nonneg (Phi_nonneg _) (hm _ _)
  have h5 : S 0 ≤ 12*∑ k ∈ Finset.range (2^d), m d k := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (Phi_le ?_) (hm _ _)
    have := ha (d+0) k
    positivity
  linarith

/-- Stop at the first passing cell, or at the last level. -/
theorem stop_cell (pass : ℕ → ℕ → Prop) (d J : ℕ) {x : ℝ} (hx : x ∈ Ioc (0:ℝ) 1) :
    (∃ k < 2^d, x ∈ Ioc (left d k) (right d k) ∧ (J = 0 ∨ pass d k)) ∨
    ∃ p < J, ∃ q < 2^(d+p), ¬ pass (d+p) q ∧ ∃ i, (i = 2*q ∨ i = 2*q+1) ∧
      x ∈ Ioc (left (d+p+1) i) (right (d+p+1) i) ∧ (p+1 = J ∨ pass (d+p+1) i) := by
  have cover (j : ℕ) (hj : j ≤ J) (i : ℕ) (hi : i < 2^(d+j))
      (hx' : x ∈ Ioc (left (d+j) i) (right (d+j) i)) (hp : j = J ∨ pass (d+j) i) :
      (∃ k < 2^d, x ∈ Ioc (left d k) (right d k) ∧ (J = 0 ∨ pass d k)) ∨
      ∃ p < J, ∃ q < 2^(d+p), ¬ pass (d+p) q ∧ ∃ i, (i = 2*q ∨ i = 2*q+1) ∧
        x ∈ Ioc (left (d+p+1) i) (right (d+p+1) i) ∧ (p+1 = J ∨ pass (d+p+1) i) := by
    induction j generalizing i with
    | zero => exact .inl ⟨i, hi, hx', hp.imp Eq.symm id⟩
    | succ j ih =>
      by_cases hf : pass (d+j) (i/2)
      · exact ih (by omega) (i/2) (parent_valid hi)
          (Ioc_subset_Ioc (parent_left (d+j) i) (parent_right _ _) hx') (.inr hf)
      · exact .inr ⟨j, by omega, i/2, parent_valid hi, hf, i, by omega, hx', hp⟩
  obtain ⟨k, hk, hmem⟩ := level_covers_Ioc (d+J) hx
  exact cover J le_rfl k hk hmem (.inl rfl)

end OracleCount
