import PrunedTree.Steps
import TailCounts.Hits

/-! # A tail bound for a count

`count_tail`: the number of observations in a fixed set leaves the window of half width 6(√(mℓ) + ℓ) around its mean m
with probability at most 2 exp(-8ℓ). It comes from the exponential moment of a binomial count (`moment`). -/

open Set MeasureTheory ProbabilityTheory
noncomputable section
namespace OracleCount.PrunedTree
variable {n : ℕ} {ν : Measure ℝ} [IsProbabilityMeasure ν] {I : Set ℝ}

/-- The exponential moment of a count, for t of either sign. -/
theorem moment (hI : MeasurableSet I) (t : ℝ) :
    Integrable (fun X : Fin n → ℝ => Real.exp (t * TailCounts.hits X I)) (sampleLaw n ν) ∧
    ∫ X : Fin n → ℝ, Real.exp (t * TailCounts.hits X I) ∂sampleLaw n ν ≤ Real.exp ((Real.exp t - 1) * (n * ν.real I)) := by
  let g : ℝ → ℝ := fun x => 1 + (Real.exp t - 1) * I.indicator (fun _ => (1:ℝ)) x
  have hg : ∀ x, Real.exp (t * I.indicator (fun _ => (1:ℝ)) x) = g x := fun x => by
    by_cases hx : x ∈ I <;> simp [g, hx]
  have e : (fun X : Fin n → ℝ => Real.exp (t * TailCounts.hits X I)) = fun X => ∏ k, g (X k) := by
    funext X
    rw [TailCounts.hits, Finset.mul_sum, Real.exp_sum]
    exact Finset.prod_congr rfl fun k _ => hg _
  have iI : Integrable (I.indicator fun _ => (1:ℝ)) ν := (integrable_const 1).indicator hI
  have gi : Integrable g ν := (integrable_const 1).add (iI.const_mul _)
  have gm : ∫ x, g x ∂ν = 1 + (Real.exp t - 1) * ν.real I := by
    rw [integral_add (integrable_const 1) (iI.const_mul _), integral_const_mul, integral_indicator hI]; simp
  rw [e]
  refine ⟨Integrable.fintype_prod fun _ => gi, ?_⟩
  rw [integral_fintype_prod_eq_pow g, gm, Fintype.card_fin]
  have h0 : 0 ≤ 1 + (Real.exp t - 1) * ν.real I := by
    rw [← gm]; exact integral_nonneg fun x => by rw [← hg]; exact (Real.exp_pos _).le
  have h1 : 1 + (Real.exp t - 1) * ν.real I ≤ Real.exp ((Real.exp t - 1) * ν.real I) := by
    linarith [Real.add_one_le_exp ((Real.exp t - 1) * ν.real I)]
  refine (pow_le_pow_left₀ h0 h1 n).trans_eq ?_
  rw [← Real.exp_natCast_mul]; congr 1; ring

theorem one_side (hI : MeasurableSet I) (t a : ℝ) :
    (sampleLaw n ν).real {X | a ≤ t * (TailCounts.hits X I - n * ν.real I)} ≤
      Real.exp ((Real.exp t - 1 - t) * (n * ν.real I) - a) := by
  obtain ⟨h1, h2⟩ := moment (n := n) (ν := ν) hI t
  set m := n * ν.real I
  have h := mul_meas_ge_le_integral_of_nonneg (μ := sampleLaw n ν)
    (ae_of_all _ fun X : Fin n → ℝ => (Real.exp_pos (t * TailCounts.hits X I)).le) h1 (Real.exp (a + t * m))
  have e : {X : Fin n → ℝ | Real.exp (a + t * m) ≤ Real.exp (t * TailCounts.hits X I)} = {X | a ≤ t * (TailCounts.hits X I - m)} := by
    ext X; simp only [mem_ofPred_eq, Real.exp_le_exp]; constructor <;> intro h <;> linarith
  rw [e] at h
  have h3 := h.trans h2
  rw [← le_div_iff₀' (Real.exp_pos _), ← Real.exp_sub] at h3
  exact h3.trans_eq (by congr 1; ring)

theorem exp_third : Real.exp (4/3) ≤ 5 := by
  have h : Real.exp (4/3) ^ 3 ≤ 5^3 := by
    rw [← Real.exp_natCast_mul, show ((3:ℕ):ℝ) * (4/3) = (4:ℕ) * 1 by norm_num, Real.exp_natCast_mul]
    have := Real.exp_one_lt_d9
    calc Real.exp 1 ^ 4 ≤ 3^4 := pow_le_pow_left₀ (Real.exp_pos _).le (by linarith) 4
      _ ≤ _ := by norm_num
  exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) h

/-- **The tail of a count.** -/
theorem count_tail (hI : MeasurableSet I) {l : ℝ} (hl : 0 ≤ l) :
    (sampleLaw n ν).real {X | 6 * (√(n * ν.real I * l) + l) < |TailCounts.hits X I - n * ν.real I|} ≤ 2 * Real.exp (-(8*l)) := by
  have hm : 0 ≤ n * ν.real I := by positivity
  have hup := one_side (n := n) (ν := ν) hI
  set m := n * ν.real I
  set u := √m
  set w := √l
  have hu : u * u = m := Real.mul_self_sqrt hm
  have hw : w * w = l := Real.mul_self_sqrt hl
  have hu0 : 0 ≤ u := Real.sqrt_nonneg _
  have hw0 : 0 ≤ w := Real.sqrt_nonneg _
  have hr : √(m * l) = u * w := Real.sqrt_mul hm l
  rw [hr]
  set s := 6 * (u * w + l)
  -- for a suitable t the exponent is small enough
  have side : ∀ t : ℝ, (Real.exp t - 1 - t) * m - |t| * s ≤ -(8*l) → ∀ E : Set (Fin n → ℝ),
      (∀ X ∈ E, |t| * s ≤ t * (TailCounts.hits X I - m)) → (sampleLaw n ν).real E ≤ Real.exp (-(8*l)) := fun t ht E hE =>
    (measureReal_mono (show E ⊆ {X | |t| * s ≤ t * (TailCounts.hits X I - m)} from hE)).trans ((hup t (|t| * s)).trans (Real.exp_le_exp.mpr ht))
  have hsub : {X : Fin n → ℝ | s < |TailCounts.hits X I - m|} ⊆ {X | s < TailCounts.hits X I - m} ∪ {X | s < m - TailCounts.hits X I} := by
    intro X hX
    rcases lt_abs.mp (show s < |TailCounts.hits X I - m| from hX) with h | h
    · exact Or.inl h
    · exact Or.inr (show s < m - TailCounts.hits X I by linarith)
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans ?_)
  rw [two_mul]
  rcases le_or_gt u (3*w) with h | h
  · refine add_le_add (side (4/3) ?_ _ fun X hX => ?_) ?_
    · rw [abs_of_pos (by norm_num)]
      have h1 : (Real.exp (4/3) - 1 - 4/3) * m ≤ 8/3 * m := mul_le_mul_of_nonneg_right (by linarith [exp_third]) hm
      have h2 := mul_le_mul_of_nonneg_left h hu0
      simp only [s]; linarith
    · rw [abs_of_pos (by norm_num)]
      have : s < TailCounts.hits X I - m := hX
      linarith
    · have : {X : Fin n → ℝ | s < m - TailCounts.hits X I} = ∅ := by
        refine eq_empty_of_forall_notMem fun X hX => ?_
        have h1 : s < m - TailCounts.hits X I := hX
        have h2 := hits_nonneg X I
        have h3 := mul_le_mul_of_nonneg_left h hu0
        have h4 := mul_nonneg hu0 hw0
        simp only [s] at h1; linarith
      rw [this, measureReal_empty]; exact (Real.exp_pos _).le
  · have hu1 : 0 < u := by linarith
    set t := 3 * w / u
    have t0 : 0 ≤ t := by positivity
    have t1 : t ≤ 1 := (div_le_one hu1).mpr h.le
    have e1 : t^2 * m = 9 * l := by rw [← hu, ← hw]; simp only [t]; field_simp; ring
    have e2 : t * (u * w) = 3 * l := by rw [← hw]; simp only [t]; field_simp
    have e3 : 18 * l ≤ t * s := by
      have : 0 ≤ t * l := by positivity
      simp only [s]; linarith
    refine add_le_add (side t ?_ _ fun X hX => ?_) (side (-t) ?_ _ fun X hX => ?_)
    · rw [abs_of_nonneg t0]
      have := mul_le_mul_of_nonneg_right ((le_abs_self _).trans
        (Real.abs_exp_sub_one_sub_id_le (x := t) (by rwa [abs_of_nonneg t0]))) hm
      linarith
    · rw [abs_of_nonneg t0]
      exact mul_le_mul_of_nonneg_left (le_of_lt hX) t0
    · rw [abs_neg, abs_of_nonneg t0]
      have := mul_le_mul_of_nonneg_right ((le_abs_self _).trans
        (Real.abs_exp_sub_one_sub_id_le (x := -t) (by rwa [abs_neg, abs_of_nonneg t0]))) hm
      rw [neg_sq] at this
      linarith
    · rw [abs_neg, abs_of_nonneg t0]
      have : s < m - TailCounts.hits X I := hX
      nlinarith [mul_le_mul_of_nonneg_left this.le t0]

end OracleCount.PrunedTree
