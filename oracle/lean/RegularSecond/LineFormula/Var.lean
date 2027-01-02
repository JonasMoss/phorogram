module

public import RegularSecond.LineFormula.Step

/-! # The variance of the squared counts on disjoint sets

With counts N_j of n observations on disjoint sets of masses p_j, the sum of
$(N_j-np_j)^2-np_j(1-p_j)$ has mean 0 and second moment at most $4n^2\sum_jp_j^2+8n$. The proof adds
the observations one by one. -/

open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.LineFormula

variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {n : ℕ} {J : Finset ℤ} {S : ℤ → Set ℝ}
variable (hS : ∀ j, MeasurableSet (S j)) (hd : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (S i) (S j))
include hS

omit [IsProbabilityMeasure ν] in
theorem measurable_sq2 : Measurable fun X : Fin n → ℝ => sq2 ν J S X :=
  Finset.measurable_sum _ fun j _ => ((measurable_dev (hS j)).pow_const 2).sub_const _

omit hS in
theorem sq2_abs_le (X : Fin n → ℝ) : |sq2 ν J S X| ≤ J.card * (2 * (n:ℝ) ^ 2 + n) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun j _ => ?_
  have h1 := dev_abs_le (ν := ν) (S j) X
  have h3 : 0 ≤ ν.real (S j) := measureReal_nonneg
  have h4 : ν.real (S j) ≤ 1 := measureReal_le_one
  have h5 : (0:ℝ) ≤ n := n.cast_nonneg
  have h6 : dev ν (S j) X ^ 2 ≤ (n:ℝ) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have h7 : 0 ≤ ν.real (S j) * (1 - ν.real (S j)) := mul_nonneg h3 (by linarith)
  have h8 : ν.real (S j) * (1 - ν.real (S j)) ≤ 1 := by nlinarith
  rw [mul_assoc, abs_le]; constructor <;> nlinarith [sq_nonneg (dev ν (S j) X), sq_nonneg (n:ℝ)]

theorem sq2_int : Integrable (fun X : Fin n → ℝ => sq2 ν J S X) (iidLaw ν n) :=
  int_bdd (measurable_sq2 hS) _ sq2_abs_le

include hd in
/-- **Mean and variance.** -/
theorem sq2_moments (n : ℕ) : (∫ X : Fin n → ℝ, sq2 ν J S X ∂iidLaw ν n = 0) ∧
    ∫ X : Fin n → ℝ, sq2 ν J S X ^ 2 ∂iidLaw ν n ≤
      4 * n ^ 2 * ∑ j ∈ J, ν.real (S j) ^ 2 + 8 * n := by
  induction n generalizing J with
  | zero => simp [sq2, dev]
  | succ n ih =>
    have mp := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => ν) 0
    let inc (X : Fin n → ℝ) (x : ℝ) : ℝ := ∑ j ∈ J, (2 * dev ν (S j) X * xi ν (S j) x +
      xi ν (S j) x ^ 2 - ν.real (S j) * (1 - ν.real (S j)))
    have e (X : Fin (n + 1) → ℝ) : sq2 ν J S X = sq2 ν J S (fun i => X i.succ) +
        inc (fun i => X i.succ) (X 0) := by
      simp only [sq2, inc]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [dev_succ]; push_cast; ring
    have trans (φ : ℝ → ℝ) (hφ : Measurable φ) (C : ℝ → ℝ) (hC : ∀ r t, |t| ≤ r → |φ t| ≤ C r) :
        ∫ X, φ (sq2 ν J S X) ∂iidLaw ν (n + 1) =
        ∫ X, ∫ x, φ (sq2 ν J S X + inc X x) ∂ν ∂iidLaw ν n := by
      let g (z : ℝ × (Fin n → ℝ)) : ℝ := φ (sq2 ν J S (Fin.cons z.1 z.2 : Fin (n + 1) → ℝ))
      have hg (z : ℝ × (Fin n → ℝ)) : g z = φ (sq2 ν J S z.2 + inc z.2 z.1) := by
        simp only [g]; rw [e]; simp
      have hc : Measurable fun z : ℝ × (Fin n → ℝ) => (Fin.cons z.1 z.2 : Fin (n + 1) → ℝ) := by
        refine Measurable.of_eval fun i => ?_
        refine Fin.cases ?_ (fun i => ?_) i
        · simpa using measurable_fst
        · simpa [Function.comp_def] using (measurable_pi_apply i).comp measurable_snd
      have hgm : Measurable g := hφ.comp ((measurable_sq2 hS).comp hc)
      have h1 := mp.integral_comp' (g := g)
      rw [show ∫ X, φ (sq2 ν J S X) ∂iidLaw ν (n + 1) = _ from
        (integral_congr_ae (.of_forall fun X => ?_)).trans h1]
      · rw [integral_prod_symm]
        · exact integral_congr_ae (.of_forall fun X => integral_congr_ae (.of_forall fun x => hg _))
        · exact int_bdd hgm _ fun z => hC _ _ (sq2_abs_le _)
      · simp only [g]
        congr 2
        ext i
        refine Fin.cases ?_ (fun i => ?_) i <;> simp [MeasurableEquiv.piFinSuccAbove, Fin.tail]
    have mi (X : Fin n → ℝ) : Measurable (inc X) := Finset.measurable_sum _ fun j _ =>
      (((measurable_xi (hS j)).const_mul _).add ((measurable_xi (hS j)).pow_const 2)).sub_const _
    have bi (X : Fin n → ℝ) : ∃ C, ∀ x, |inc X x| ≤ C := by
      refine ⟨(J.card * (2 * ((n + 1 : ℕ):ℝ) ^ 2 + (n + 1 : ℕ)) + J.card * (2 * (n:ℝ) ^ 2 + n)),
        fun x => ?_⟩
      have h1 := e (Fin.cons x X)
      simp only [Fin.cons_succ, Fin.cons_zero] at h1
      rw [show inc X x = sq2 ν J S (Fin.cons x X : Fin (n + 1) → ℝ) - sq2 ν J S X by linarith]
      exact (abs_sub _ _).trans (add_le_add (sq2_abs_le _) (sq2_abs_le _))
    have ii (X) : Integrable (inc X) ν := by obtain ⟨C, hC⟩ := bi X; exact int_bdd (mi X) C hC
    have ii2 (X) : Integrable (fun x => inc X x ^ 2) ν := by
      obtain ⟨C, hC⟩ := bi X
      exact int_bdd ((mi X).pow_const 2) (C ^ 2) fun x => by
        rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hC x) 2
    have st (X : Fin n → ℝ) := step (ν := ν) hS hd fun j => dev ν (S j) X
    constructor
    · refine (trans id measurable_id id fun _ _ h => h).trans ?_
      rw [← (ih hd).1]
      refine integral_congr_ae (.of_forall fun X => ?_)
      simp only [id]
      rw [integral_add (integrable_const _) (ii X), (st X).1]; simp
    · rw [trans (fun t => t ^ 2) (by fun_prop) (fun r => r ^ 2) fun r t h => by
        rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) h 2]
      have i1 : Integrable (fun X : Fin n → ℝ => sq2 ν J S X ^ 2) (iidLaw ν n) :=
        int_bdd ((measurable_sq2 hS).pow_const 2) _ fun X => by
          rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (sq2_abs_le X) 2
      have i2 (j) : Integrable (fun X : Fin n → ℝ => dev ν (S j) X ^ 2) (iidLaw ν n) :=
        int_bdd ((measurable_dev (hS j)).pow_const 2) ((n:ℝ) ^ 2) fun X => by
          rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (dev_abs_le _ X) 2
      have i3 : Integrable (fun X : Fin n → ℝ =>
          8 * ∑ j ∈ J, dev ν (S j) X ^ 2 * ν.real (S j)) (iidLaw ν n) :=
        (integrable_finsetSum _ fun j _ => (i2 j).mul_const _).const_mul 8
      have m2 (j) (hj : j ∈ J) : ∫ X : Fin n → ℝ, dev ν (S j) X ^ 2 ∂iidLaw ν n ≤
          n * ν.real (S j) := by
        have h := (ih (J := {j}) (by simp +contextual)).1
        simp only [sq2, Finset.sum_singleton] at h
        rw [integral_sub (i2 j) (integrable_const _)] at h
        simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at h
        have h3 : 0 ≤ ν.real (S j) := measureReal_nonneg
        nlinarith [mul_nonneg n.cast_nonneg (mul_nonneg h3 h3), (n.cast_nonneg : (0:ℝ) ≤ n)]
      calc _ ≤ ∫ X : Fin n → ℝ, (sq2 ν J S X ^ 2 +
              (8 * ∑ j ∈ J, dev ν (S j) X ^ 2 * ν.real (S j) + 8)) ∂iidLaw ν n := by
            refine integral_mono_of_nonneg (.of_forall fun X => integral_nonneg fun _ => sq_nonneg _)
              (i1.add (i3.add (integrable_const _))) (.of_forall fun X => ?_)
            have : ∀ x, (sq2 ν J S X + inc X x) ^ 2 =
                sq2 ν J S X ^ 2 + 2 * sq2 ν J S X * inc X x + inc X x ^ 2 := fun x => by ring
            simp only [this]
            have i5 : Integrable (fun x => sq2 ν J S X ^ 2 + 2 * sq2 ν J S X * inc X x) ν :=
              (integrable_const _).add ((ii X).const_mul _)
            rw [integral_add i5 (ii2 X),
              integral_add (integrable_const _) ((ii X).const_mul _), integral_const_mul, (st X).1]
            have := (st X).2
            simp only [integral_const, probReal_univ, smul_eq_mul, one_mul, mul_zero, add_zero]
            exact add_le_add le_rfl this
        _ = (∫ X : Fin n → ℝ, sq2 ν J S X ^ 2 ∂iidLaw ν n) +
            (8 * ∑ j ∈ J, (∫ X : Fin n → ℝ, dev ν (S j) X ^ 2 ∂iidLaw ν n) * ν.real (S j) + 8) := by
            have i4 : Integrable (fun X : Fin n → ℝ =>
                8 * ∑ j ∈ J, dev ν (S j) X ^ 2 * ν.real (S j) + 8) (iidLaw ν n) :=
              i3.add (integrable_const _)
            rw [integral_add i1 i4, integral_add i3 (integrable_const _),
              integral_const_mul, integral_finsetSum _ fun j _ => (i2 j).mul_const _]
            simp only [integral_mul_const]; simp
        _ ≤ (4 * n ^ 2 * ∑ j ∈ J, ν.real (S j) ^ 2 + 8 * n) +
            (8 * ∑ j ∈ J, (n * ν.real (S j)) * ν.real (S j) + 8) := by
            refine add_le_add (ih hd).2 (add_le_add (mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun j hj => ?_) (by norm_num)) le_rfl)
            exact mul_le_mul_of_nonneg_right (m2 j hj) measureReal_nonneg
        _ ≤ _ := by
            have h0 : 0 ≤ ∑ j ∈ J, ν.real (S j) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
            have h1 : ∑ j ∈ J, (n * ν.real (S j)) * ν.real (S j) =
                n * ∑ j ∈ J, ν.real (S j) ^ 2 := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
            rw [h1]; push_cast; nlinarith

end OracleCount.RegularSecond.LineFormula
