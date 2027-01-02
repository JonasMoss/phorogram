import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Moments.Basic
import Mathlib.Analysis.Complex.Exponential

/-!
# Many large deviations at once

Take functions ψ i bounded by 1 with disjoint supports, each of probability at most q. The chance that
all their sums over an iid sample are at distance s or more from their means decays exponentially in
the number of functions. The sums need not be independent.
-/

open MeasureTheory ProbabilityTheory Set Real
noncomputable section
namespace GreedyPool

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {n : ℕ}

theorem one_deviation {Ψ : ℝ → ℝ} (hm : Measurable Ψ) (h1 : ∀ x, |Ψ x| ≤ 1) {t Q a : ℝ}
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hQ : ∫ x, Ψ x^2 ∂μ ≤ Q) :
    (Measure.pi fun _ : Fin n => μ).real {X | a ≤ ∑ k, Ψ (X k) - n * ∫ x, Ψ x ∂μ} ≤
      exp (-t*a + n*(t^2*Q)) := by
  let v := ∫ x, Ψ x ∂μ
  have i1 : Integrable Ψ μ := Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ h1)
  have i2 : Integrable (fun x => Ψ x^2) μ := Integrable.of_bound (hm.pow_const 2).aestronglyMeasurable
    1 (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_one₀ (abs_nonneg _) (h1 x))
  have habs (x : ℝ) : |t * Ψ x| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg ht]
    exact (mul_le_of_le_one_right ht (h1 x)).trans ht'
  have i3 : Integrable (fun x => exp (t * Ψ x)) μ :=
    Integrable.of_bound (hm.const_mul t).exp.aestronglyMeasurable (exp 1) (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (exp_pos _).le]
      exact exp_le_exp.mpr ((le_abs_self _).trans (habs x)))
  have hS : Measurable fun X : Fin n → ℝ => ∑ k, Ψ (X k) :=
    Finset.measurable_sum _ fun k _ => hm.comp (measurable_pi_apply k)
  have hbd (X : Fin n → ℝ) : t * ∑ k, Ψ (X k) ≤ n := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun k _ => (le_abs_self _).trans (habs (X k))).trans ?_
    simp
  have i4 : Integrable (fun X : Fin n → ℝ => exp (t * ∑ k, Ψ (X k))) (Measure.pi fun _ => μ) :=
    Integrable.of_bound (hS.const_mul t).exp.aestronglyMeasurable (exp n) (ae_of_all _ fun X => by
      rw [Real.norm_of_nonneg (exp_pos _).le]
      exact exp_le_exp.mpr (hbd X))
  have hone : ∫ x, exp (t * Ψ x) ∂μ ≤ exp (t*v + t^2*Q) := by
    have h : ∫ x, exp (t * Ψ x) ∂μ ≤ ∫ x, (1 + t * Ψ x + t^2 * Ψ x^2) ∂μ := by
      refine integral_mono i3 (((integrable_const _).add (i1.const_mul t)).add (i2.const_mul _))
        fun x => ?_
      have := (abs_le.mp (abs_exp_sub_one_sub_id_le (habs x))).2
      rw [mul_pow] at this
      beta_reduce
      linarith
    refine h.trans (le_trans ?_ (add_one_le_exp _))
    have h2 : ∫ x, (1 + t * Ψ x + t^2 * Ψ x^2) ∂μ = 1 + t*v + t^2 * ∫ x, Ψ x^2 ∂μ := by
      have j1 : Integrable (fun x => t * Ψ x) μ := i1.const_mul t
      have j2 : Integrable (fun x => t^2 * Ψ x^2) μ := i2.const_mul _
      have j3 : Integrable (fun x => 1 + t * Ψ x) μ := (integrable_const _).add j1
      rw [integral_add j3 j2, integral_add (integrable_const _) j1, integral_const_mul,
        integral_const_mul]
      simp [v]
    rw [h2]
    have := mul_le_mul_of_nonneg_left hQ (sq_nonneg t)
    linarith
  have hmgf : mgf (fun X : Fin n → ℝ => ∑ k, Ψ (X k)) (Measure.pi fun _ => μ) t ≤
      exp (n*(t*v + t^2*Q)) := by
    have h : mgf (fun X : Fin n → ℝ => ∑ k, Ψ (X k)) (Measure.pi fun _ => μ) t =
        (∫ x, exp (t * Ψ x) ∂μ)^n := by
      have h2 := integral_fintype_prod_eq_pow (ι := Fin n) (μ := μ) (fun x => exp (t * Ψ x))
      rw [Fintype.card_fin] at h2
      rw [← h2, mgf]
      refine integral_congr_ae (ae_of_all _ fun X => ?_)
      beta_reduce
      rw [Finset.mul_sum, exp_sum]
    rw [h, exp_natCast_mul]
    exact pow_le_pow_left₀ (integral_nonneg fun _ => (exp_pos _).le) hone n
  have hset : {X : Fin n → ℝ | a ≤ ∑ k, Ψ (X k) - n * v} = {X | a + n*v ≤ ∑ k, Ψ (X k)} := by
    ext X; simp only [mem_ofPred_eq, le_sub_iff_add_le]
  change (Measure.pi fun _ : Fin n => μ).real {X | a ≤ ∑ k, Ψ (X k) - n * v} ≤ _
  rw [hset]
  refine (measure_ge_le_exp_mul_mgf _ ht i4).trans
    ((mul_le_mul_of_nonneg_left hmgf (exp_pos _).le).trans_eq ?_)
  rw [← exp_add]
  congr 1; ring

theorem many_deviations {ι : Type} [DecidableEq ι] (I : Finset ι) {ψ : ι → ℝ → ℝ} {A : ι → Set ℝ}
    (hm : ∀ i, Measurable (ψ i)) (hA : ∀ i, MeasurableSet (A i)) (hψ : ∀ i x, x ∉ A i → ψ i x = 0)
    (hψ' : ∀ i x, |ψ i x| ≤ 1) (hd : ∀ i j x, x ∈ A i → x ∈ A j → i = j) {q t s : ℝ}
    (hq : ∀ i ∈ I, μ.real (A i) ≤ q) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    (Measure.pi fun _ : Fin n => μ).real
        {X | ∀ i ∈ I, s ≤ |∑ k, ψ i (X k) - n * ∫ x, ψ i x ∂μ|} ≤
      exp (I.card * (log 2 - t*s + n*(t^2*q))) := by
  classical
  let σ (S : Finset ι) (i : ι) : ℝ := if i ∈ S then 1 else -1
  let Ψ (S : Finset ι) (x : ℝ) : ℝ := ∑ i ∈ I, σ S i * ψ i x
  have hσ (S i) : |σ S i| = 1 := by unfold σ; split <;> simp
  have hi (i) : Integrable (ψ i) μ := Integrable.of_bound (hm i).aestronglyMeasurable 1 (ae_of_all _ (hψ' i))
  -- at each place at most one term is nonzero
  have hone (S x) : |Ψ S x| ≤ ∑ i ∈ I, (A i).indicator (fun _ => (1:ℝ)) x ∧ |Ψ S x| ≤ 1 := by
    by_cases h : ∃ i ∈ I, x ∈ A i
    · obtain ⟨i, hiI, hx⟩ := h
      have h0 (j) (hj : j ≠ i) : x ∉ A j := fun hx' => hj (hd j i x hx' hx)
      have h1 : Ψ S x = σ S i * ψ i x := Finset.sum_eq_single_of_mem i hiI fun j _ hj => by
        rw [hψ j x (h0 j hj), mul_zero]
      have h2 : ∑ i ∈ I, (A i).indicator (fun _ => (1:ℝ)) x = 1 := by
        rw [Finset.sum_eq_single_of_mem i hiI fun j _ hj => indicator_of_notMem (h0 j hj) _,
          indicator_of_mem hx]
      rw [h1, h2, abs_mul, hσ, one_mul]
      exact ⟨hψ' i x, hψ' i x⟩
    · push Not at h
      have h1 : Ψ S x = 0 := Finset.sum_eq_zero fun i hiI => by rw [hψ i x (h i hiI), mul_zero]
      rw [h1, abs_zero]
      exact ⟨Finset.sum_nonneg fun i _ => indicator_nonneg (fun _ _ => zero_le_one) _, zero_le_one⟩
  have hΨm (S) : Measurable (Ψ S) := Finset.measurable_sum _ fun i _ => (hm i).const_mul _
  have hsq (S) : ∫ x, Ψ S x^2 ∂μ ≤ I.card * q := by
    have h1 : ∫ x, ∑ i ∈ I, (A i).indicator (fun _ => (1:ℝ)) x ∂μ ≤ I.card * q := by
      rw [integral_finsetSum _ fun i _ => (integrable_const 1).indicator (hA i)]
      refine (Finset.sum_le_sum fun i hiI => ?_).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
      rw [integral_indicator_const _ (hA i), smul_eq_mul, mul_one]
      exact hq i hiI
    refine le_trans (integral_mono_of_nonneg (ae_of_all _ fun x => sq_nonneg _)
      (integrable_finsetSum _ fun i _ => (integrable_const 1).indicator (hA i))
      (ae_of_all _ fun x => ?_)) h1
    beta_reduce
    rw [← sq_abs, sq]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hone S x).2).trans (hone S x).1
  let E (S : Finset ι) : Set (Fin n → ℝ) :=
    {X | I.card * s ≤ ∑ k, Ψ S (X k) - n * ∫ x, Ψ S x ∂μ}
  have hsub : {X : Fin n → ℝ | ∀ i ∈ I, s ≤ |∑ k, ψ i (X k) - n * ∫ x, ψ i x ∂μ|} ⊆
      ⋃ S ∈ I.powerset, E S := by
    intro X hX
    let V (i : ι) := ∑ k, ψ i (X k) - n * ∫ x, ψ i x ∂μ
    let S := I.filter fun i => 0 ≤ V i
    refine mem_iUnion₂.mpr ⟨S, Finset.mem_powerset.mpr (Finset.filter_subset _ _), ?_⟩
    change I.card * s ≤ ∑ k, Ψ S (X k) - n * ∫ x, Ψ S x ∂μ
    have h1 : ∑ k, Ψ S (X k) - n * ∫ x, Ψ S x ∂μ = ∑ i ∈ I, σ S i * V i := by
      have h2 : ∫ x, Ψ S x ∂μ = ∑ i ∈ I, σ S i * ∫ x, ψ i x ∂μ := by
        change ∫ x, ∑ i ∈ I, σ S i * ψ i x ∂μ = _
        rw [integral_finsetSum _ fun i _ => (hi i).const_mul _]
        exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _
      rw [h2, Finset.sum_comm, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.mul_sum]
      change _ = σ S i * (_ - _)
      ring
    rw [h1, ← nsmul_eq_mul]
    refine Finset.card_nsmul_le_sum _ _ _ fun i hiI => (hX i hiI).trans_eq ?_
    change |V i| = _
    by_cases h : 0 ≤ V i
    · have : i ∈ S := Finset.mem_filter.mpr ⟨hiI, h⟩
      simp only [σ, this, ite_true, one_mul, abs_of_nonneg h]
    · have : i ∉ S := fun h' => h (Finset.mem_filter.mp h').2
      simp only [σ, this, ite_false, neg_one_mul, abs_of_neg (not_le.mp h)]
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans ((measureReal_biUnion_finset_le (μ := Measure.pi fun _ : Fin n => μ) I.powerset E).trans ?_)
  refine (Finset.sum_le_sum fun S _ => one_deviation (n := n) (a := I.card * s) (hΨm S)
    (fun x => (hone S x).2) ht ht' (hsq S)).trans_eq ?_
  have h2 : ((2^I.card : ℕ) : ℝ) = exp (I.card * log 2) := by
    rw [exp_natCast_mul, exp_log two_pos]; push_cast; rfl
  rw [Finset.sum_const, Finset.card_powerset, nsmul_eq_mul, h2, ← exp_add]
  congr 1; ring

end GreedyPool
