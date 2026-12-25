module

public import RegularSecond.Basic

/-! # The one-sided bound (Q3)

Sums of independent nonnegative variables have a Gaussian lower tail with their second moments in
place of variances, and no further terms. The noise of a histogram is such a sum. -/

open MeasureTheory ProbabilityTheory Set Real
open scoped BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond

variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}

theorem exp_neg_le {y : ℝ} (hy : 0 ≤ y) : exp (-y) ≤ 1 - y + y ^ 2 / 2 := by
  let F : ℝ → ℝ := fun y => 1 - y + y ^ 2 / 2 - exp (-y)
  have hd (x : ℝ) : HasDerivAt F (-1 + x + exp (-x)) x := by
    have h1 : HasDerivAt (fun x : ℝ => exp (-x)) (-exp (-x)) x := by
      simpa using (hasDerivAt_neg x).exp
    refine ((((hasDerivAt_id x).const_sub 1).add (((hasDerivAt_id x).pow 2).div_const 2)).sub
      h1).congr_deriv ?_
    simp
  have hm : MonotoneOn F (Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun x _ => (hd x).continuousAt.continuousWithinAt)
    (fun x _ => (hd x).differentiableAt.differentiableWithinAt) fun x _ => by
      rw [(hd x).deriv]
      linarith [add_one_le_exp (-x)]
  have h := hm self_mem_Ici hy hy
  simp only [F] at h
  norm_num at h
  linarith

theorem mgf_neg_le [IsProbabilityMeasure P] {Y : Ω → ℝ} (h0 : ∀ᵐ ω ∂P, 0 ≤ Y ω)
    (hi : MemLp Y 2 P) {t : ℝ} (ht : 0 ≤ t) :
    mgf Y P (-t) ≤ exp (-t * P[Y] + t ^ 2 / 2 * P[fun ω => Y ω ^ 2]) := by
  have i1 : Integrable Y P := hi.integrable one_le_two
  have i2 : Integrable (fun ω => Y ω ^ 2) P := hi.integrable_sq
  have i4 : Integrable (fun ω => 1 - t * Y ω) P := (integrable_const 1).sub (i1.const_mul t)
  have i3 : Integrable (fun ω => 1 - t * Y ω + t ^ 2 / 2 * Y ω ^ 2) P :=
    i4.add (i2.const_mul _)
  calc mgf Y P (-t) ≤ ∫ ω, (1 - t * Y ω + t ^ 2 / 2 * Y ω ^ 2) ∂P := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => (exp_pos _).le) i3 ?_
        filter_upwards [h0] with ω hω
        have := exp_neg_le (mul_nonneg ht hω)
        rw [neg_mul]
        linarith [this, mul_pow t (Y ω) 2]
    _ = -t * P[Y] + t ^ 2 / 2 * P[fun ω => Y ω ^ 2] + 1 := by
        rw [integral_add i4 (i2.const_mul _),
          integral_sub (integrable_const 1) (i1.const_mul t), integral_const_mul,
          integral_const_mul]
        simp
        ring
    _ ≤ _ := add_one_le_exp _

/-- **Lower tail.** No upper bound on the variables is needed. -/
theorem lower_tail [IsProbabilityMeasure P] {Y : ι → Ω → ℝ} {s : Finset ι} {V t : ℝ}
    (hind : iIndepFun Y P) (hm : ∀ i, Measurable (Y i)) (h0 : ∀ i, ∀ ω, 0 ≤ Y i ω)
    (hi : ∀ i ∈ s, MemLp (Y i) 2 P) (hV : 0 < V) (hs : ∑ i ∈ s, P[fun ω => Y i ω ^ 2] ≤ V)
    (ht : 0 ≤ t) :
    P.real {ω | ∑ i ∈ s, Y i ω ≤ ∑ i ∈ s, P[Y i] - t} ≤ exp (-(t ^ 2 / (2 * V))) := by
  set u := t / V
  have hu : 0 ≤ u := by positivity
  have hint : Integrable (fun ω => exp (-u * (∑ i ∈ s, Y i) ω)) P := by
    have hmm : Measurable fun ω => exp (-u * (∑ i ∈ s, Y i) ω) := by
      simp only [Finset.sum_apply]
      exact ((Finset.measurable_sum s fun i _ => hm i).const_mul (-u)).exp
    refine Integrable.of_bound (C := 1) hmm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_exp, exp_le_one_iff, Finset.sum_apply, neg_mul]
    exact neg_nonpos.mpr (mul_nonneg hu (Finset.sum_nonneg fun i _ => h0 i ω))
  have h1 := measure_le_le_exp_mul_mgf (X := ∑ i ∈ s, Y i) (∑ i ∈ s, P[Y i] - t)
    (neg_nonpos.mpr hu) hint
  simp only [Finset.sum_apply] at h1
  refine h1.trans ?_
  rw [hind.mgf_sum hm s]
  have h2 : ∏ i ∈ s, mgf (Y i) P (-u) ≤
      ∏ i ∈ s, exp (-u * P[Y i] + u ^ 2 / 2 * P[fun ω => Y i ω ^ 2]) :=
    Finset.prod_le_prod₀ (fun _ _ => mgf_nonneg) fun i hs' =>
      mgf_neg_le (Filter.Eventually.of_forall (h0 i)) (hi i hs') hu
  rw [← exp_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h2
  refine (mul_le_mul_of_nonneg_left h2 (exp_pos _).le).trans ?_
  rw [← exp_add, exp_le_exp]
  have h3 : u ^ 2 / 2 * ∑ i ∈ s, P[fun ω => Y i ω ^ 2] ≤ u ^ 2 / 2 * V := by gcongr
  have h4 : u ^ 2 / 2 * V - u * t = -(t ^ 2 / (2 * V)) := by simp only [u]; field_simp; ring
  linarith

end OracleCount.RegularSecond
