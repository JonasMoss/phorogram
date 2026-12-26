module

public import RegularSecond.Gap.Flow
public import RegularSecond.Maxima.Scale
public import RegularSecond.Maxima.Tail

/-! # The rare event in the proof of the gap lemma

Off it all forms are at most $4\sqrt{\log N}$, and all the products $(B_iw)^\top B_jw$ are close to
their means. -/

open MeasureTheory ProbabilityTheory Real Set Matrix
open scoped BigOperators ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Gap
open Maxima

variable {κ : Type*} [Fintype κ] {A B : Matrix κ κ ℝ} {q : ℝ}

/-- The symmetrized product. -/
def prodForm (A B : Matrix κ κ ℝ) : Matrix κ κ ℝ := (1/2 : ℝ) • (A * B + B * A)

theorem prodForm_symm (hA : A.IsSymm) (hB : B.IsSymm) : (prodForm A B).IsSymm := by
  unfold prodForm Matrix.IsSymm
  rw [transpose_smul, transpose_add, transpose_mul, transpose_mul, hA, hB, add_comm]

theorem opBound_mul {q' : ℝ} (hA : OpBound A q) (hB : OpBound B q') : OpBound (A * B) (q * q') := by
  rw [opBound_iff] at hA hB ⊢
  refine ⟨mul_nonneg hA.1 hB.1, fun w => ?_⟩
  rw [← mulVec_mulVec]
  calc _ ≤ q ^ 2 * (B *ᵥ w ⬝ᵥ B *ᵥ w) := hA.2 _
    _ ≤ q ^ 2 * (q' ^ 2 * (w ⬝ᵥ w)) := by gcongr; exact hB.2 w
    _ = _ := by ring

theorem prodForm_op (hA : OpBound A q) (hB : OpBound B q) : OpBound (prodForm A B) (q * q) := by
  have h := opBound_smul (opBound_add (opBound_mul hA hB) (opBound_mul hB hA)) (1/2)
  rw [abs_of_pos (by norm_num : (0:ℝ) < 1/2)] at h
  rw [show 1 / 2 * (2 * (q * q)) = q * q by ring] at h
  exact h

theorem sum_sq_mul (hA : OpBound A q) (B : Matrix κ κ ℝ) :
    ∑ j, ∑ k, (A * B) j k ^ 2 ≤ q ^ 2 * ∑ j, ∑ k, B j k ^ 2 := by
  rw [Finset.sum_comm, Finset.sum_comm (f := fun j k => B j k ^ 2), Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  exact hA.2 fun j => B j k

theorem prodForm_var (hA : OpBound A q) (hB : OpBound B q) (h1 : ∑ j, ∑ k, A j k ^ 2 ≤ 1)
    (h2 : ∑ j, ∑ k, B j k ^ 2 ≤ 1) : gVar (prodForm A B) 0 ≤ 2 * q ^ 2 := by
  have a1 := sum_sq_mul hA B
  have a2 := sum_sq_mul hB A
  have a3 : ∑ j, ∑ k, prodForm A B j k * prodForm A B j k ≤
      1/2 * ∑ j, ∑ k, (A * B) j k ^ 2 + 1/2 * ∑ j, ∑ k, (B * A) j k ^ 2 := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => ?_
    have : prodForm A B j k = 1/2 * ((A * B) j k + (B * A) j k) := by
      simp [prodForm]
    rw [this]
    nlinarith [sq_nonneg ((A * B) j k - (B * A) j k)]
  have a4 := mul_le_mul_of_nonneg_left h1 (sq_nonneg q)
  have a5 := mul_le_mul_of_nonneg_left h2 (sq_nonneg q)
  simp only [gVar, gCov, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
  linarith

/-- $\mathrm{tr}AB$ for symmetric matrices. -/
def dotM (A B : Matrix κ κ ℝ) : ℝ := ∑ j, ∑ k, A j k * B j k

theorem prodForm_eval (hA : A.IsSymm) (hB : B.IsSymm) (w : κ → ℝ) :
    gForm (prodForm A B) 0 w = A *ᵥ w ⬝ᵥ B *ᵥ w - dotM A B := by
  have h1 : w ⬝ᵥ (A * B) *ᵥ w = A *ᵥ w ⬝ᵥ B *ᵥ w := by
    rw [← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, hA]
  have h2 : w ⬝ᵥ (B * A) *ᵥ w = A *ᵥ w ⬝ᵥ B *ᵥ w := by
    rw [← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, hB, dotProduct_comm]
  have h3 : (A * B).trace = dotM A B := by
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    exact congrArg (A j k * ·) (hB.apply j k)
  rw [gForm_eq, prodForm, smul_mulVec, add_mulVec, dotProduct_smul, dotProduct_add, h1, h2,
    trace_smul, trace_add, trace_mul_comm B A, h3, zero_dotProduct]
  simp only [smul_eq_mul]; ring

theorem prod_tail_one (hA : A.IsSymm) (hB : B.IsSymm) (hqA : OpBound A q) (hqB : OpBound B q)
    (hq : 0 < q) (hq1 : q ≤ 1) (h1 : ∑ j, ∑ k, A j k ^ 2 ≤ 1) (h2 : ∑ j, ∑ k, B j k ^ 2 ≤ 1) (c : ℝ) :
    (normalLaw κ).real {w | c ≤ A *ᵥ w ⬝ᵥ B *ᵥ w - dotM A B} ≤ exp (1 - c / (8 * q)) := by
  have h0 : 0 ≤ 1 / (8 * q) := by positivity
  have hθ : 1 / (8 * q) * (q * q) ≤ 1 / 8 := by
    calc _ = q / 8 := by field_simp
      _ ≤ _ := by linarith
  have hS := prodForm_symm hA hB
  have ho := prodForm_op hqA hqB
  have hv := prodForm_var hqA hqB h1 h2
  have hE : (1 / (8 * q)) ^ 2 / 2 * gVar (prodForm A B) 0 * (1 + 8 * (1 / (8 * q) * (q * q))) ≤ 1 := by
    have : 0 ≤ 1 / (8 * q) * (q * q) := by positivity
    calc _ ≤ (1 / (8 * q)) ^ 2 / 2 * (2 * q ^ 2) * (1 + 8 * (1/8)) := by gcongr
      _ = 1 / 32 := by field_simp; norm_num
      _ ≤ 1 := by norm_num
  have h := upper_tail h0 (mgf_form_integrable hS ho 0 h0 hθ)
    ((mgf_form hS ho 0 h0 hθ).2.trans (exp_le_exp.2 hE)) (x := c)
  simp only [prodForm_eval hA hB] at h
  refine h.trans_eq ?_
  congr 1; ring

/-- One product. -/
theorem prod_tail (hA : A.IsSymm) (hB : B.IsSymm) (hqA : OpBound A q) (hqB : OpBound B q)
    (hq : 0 < q) (hq1 : q ≤ 1) (h1 : ∑ j, ∑ k, A j k ^ 2 ≤ 1) (h2 : ∑ j, ∑ k, B j k ^ 2 ≤ 1) (c : ℝ) :
    (normalLaw κ).real {w | c < |A *ᵥ w ⬝ᵥ B *ᵥ w - dotM A B|} ≤ 2 * exp (1 - c / (8 * q)) := by
  have t1 := prod_tail_one hA hB hqA hqB hq hq1 h1 h2 c
  have t2 := prod_tail_one (A := -A) hA.neg hB (by simpa using opBound_smul hqA (-1)) hqB hq hq1
    (by simpa using h1) h2 c
  have e (w : κ → ℝ) : (-A) *ᵥ w ⬝ᵥ B *ᵥ w - dotM (-A) B = -(A *ᵥ w ⬝ᵥ B *ᵥ w - dotM A B) := by
    have : dotM (-A) B = -dotM A B := by
      simp only [dotM, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => neg_mul _ _
    rw [this, neg_mulVec, neg_dotProduct]; ring
  simp only [e] at t2
  refine (measureReal_mono fun w hw => ?_).trans ((measureReal_union_le _ _).trans
    ((add_le_add t1 t2).trans_eq (by ring)))
  rcases lt_abs.mp hw.out with h | h
  · exact .inl h.le
  · exact .inr h.le

/-- One form. -/
theorem form_tail (hA : A.IsSymm) (hqA : OpBound A q) (h1 : ∑ j, ∑ k, A j k ^ 2 ≤ 1) {r : ℝ}
    (hr : 0 ≤ r) (hrq : r * q ≤ 1/8) :
    (normalLaw κ).real {w | 4 * r < gForm A 0 w} ≤ exp (-(2 * r ^ 2)) := by
  have hv : gVar A 0 ≤ 2 := by
    simp only [pow_two] at h1
    simp only [gVar, gCov, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
    linarith
  have hB : r ^ 2 / 2 * gVar A 0 * (1 + 8 * (r * q)) ≤ 2 * r ^ 2 := by
    have : 0 ≤ r * q := mul_nonneg hr hqA.1
    calc _ ≤ r ^ 2 / 2 * 2 * (1 + 8 * (1/8)) := by gcongr
      _ = _ := by ring
  have h := upper_tail hr (mgf_form_integrable hA hqA 0 hr hrq)
    ((mgf_form hA hqA 0 hr hrq).2.trans (exp_le_exp.2 hB)) (x := 4 * r)
  refine (measureReal_mono fun w hw => le_of_lt hw.out).trans (h.trans_eq ?_)
  congr 1; ring

variable {ι : Type*} [Fintype ι]

/-- The good event. -/
def Good (B : ι → Matrix κ κ ℝ) (c r : ℝ) (w : κ → ℝ) : Prop :=
  (∀ i, gForm (B i) 0 w ≤ 4 * r) ∧ ∀ i j, |B i *ᵥ w ⬝ᵥ B j *ᵥ w - dotM (B i) (B j)| ≤ c

theorem good_likely (B : ι → Matrix κ κ ℝ) {N c : ℝ} (hN : 1 ≤ N) (hc : Fintype.card ι ≤ N)
    (hs : ∀ i, (B i).IsSymm) (hq : ∀ i, OpBound (B i) q) (hq0 : 0 < q) (hq1 : q ≤ 1)
    (h1 : ∀ i, ∑ j, ∑ k, B i j k ^ 2 ≤ 1) (hr : √(log N) * q ≤ 1/8) (hcq : 24 * (q * log N) ≤ c) :
    (normalLaw κ).real {w | ¬ Good B c (√(log N)) w} ≤ 7 / N := by
  have hN0 : 0 < N := by linarith
  have hL := log_nonneg hN
  have e1 : exp (-(2 * √(log N) ^ 2)) = 1 / N ^ 2 := by
    rw [sq_sqrt hL, exp_neg, show 2 * log N = log (N ^ 2) by rw [log_pow]; norm_num,
      exp_log (by positivity), one_div]
  have e2 : 2 * exp (1 - c / (8 * q)) ≤ 6 / N ^ 3 := by
    have h3 : 3 * log N ≤ c / (8 * q) := by rw [le_div_iff₀ (by positivity)]; linarith
    have h4 : exp (1 - 3 * log N) = exp 1 / N ^ 3 := by
      rw [exp_sub, show 3 * log N = log (N ^ 3) by rw [log_pow]; norm_num, exp_log (by positivity)]
    have h5 : exp (1 - c / (8 * q)) ≤ exp 1 / N ^ 3 := h4 ▸ exp_le_exp.2 (by linarith)
    calc _ ≤ 2 * (3 / N ^ 3) := by gcongr; exact h5.trans (by gcongr; linarith [exp_one_lt_d9])
      _ = _ := by ring
  have hsub : {w | ¬ Good B c (√(log N)) w} ⊆ (⋃ i, {w | 4 * √(log N) < gForm (B i) 0 w}) ∪
      ⋃ i, ⋃ j, {w | c < |B i *ᵥ w ⬝ᵥ B j *ᵥ w - dotM (B i) (B j)|} := by
    intro w hw
    simp only [Good, mem_ofPred_eq, not_and_or, not_forall, not_le] at hw
    rcases hw with ⟨i, h⟩ | ⟨i, j, h⟩
    · exact Or.inl (mem_iUnion.2 ⟨i, h⟩)
    · exact Or.inr (mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨j, h⟩⟩)
  have b1 : (normalLaw κ).real (⋃ i, {w | 4 * √(log N) < gForm (B i) 0 w}) ≤ N * (1 / N ^ 2) := by
    refine (measureReal_iUnion_fintype_le _).trans ((Finset.sum_le_sum fun i _ =>
      form_tail (hs i) (hq i) (h1 i) (sqrt_nonneg _) hr).trans ?_)
    rw [e1, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    gcongr
  have b2 : (normalLaw κ).real (⋃ i, ⋃ j, {w | c < |B i *ᵥ w ⬝ᵥ B j *ᵥ w - dotM (B i) (B j)|}) ≤
      N * (N * (6 / N ^ 3)) := by
    refine (measureReal_iUnion_fintype_le _).trans ((Finset.sum_le_sum fun i _ =>
      (measureReal_iUnion_fintype_le _).trans (Finset.sum_le_sum fun j _ =>
        (prod_tail (hs i) (hs j) (hq i) (hq j) hq0 hq1 (h1 i) (h1 j) c).trans e2)).trans ?_)
    simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    gcongr
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans ((add_le_add b1 b2).trans_eq ?_))
  field_simp; norm_num

end OracleCount.RegularSecond.Gap
