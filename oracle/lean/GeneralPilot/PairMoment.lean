module

public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

/-! # Second moments of means and of ordered pair averages

`pairMean_sq_le` bounds the second moment of a pair average whose two one-variable means
vanish. `devMean_sq_le` does the same for the mean of a function of one observation. -/

open MeasureTheory Set ProbabilityTheory
noncomputable section
@[expose] public section
namespace OracleCount.GeneralPilot

variable {α : Type*} [MeasurableSpace α] {P : Measure α} [IsProbabilityMeasure P] {n : ℕ}
  {W : α → α → ℝ} {h : α → ℝ}

/-- The average of W over the ordered pairs of distinct observations. -/
def pairMean (W : α → α → ℝ) (X : Fin n → α) : ℝ :=
  (∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag, W (X p.1) (X p.2)) / ((n:ℝ) * (n - 1))

/-- The mean of h over the sample minus its expectation. -/
def devMean (P : Measure α) (h : α → ℝ) (X : Fin n → α) : ℝ :=
  (∑ i, h (X i)) / n - ∫ t, h t ∂P

/-- Two distinct coordinates have the product law. -/
theorem pair_law {i j : Fin n} (hij : i ≠ j) :
    MeasurePreserving (fun X : Fin n → α => (X i, X j)) (Measure.pi fun _ => P) (P.prod P) := by
  refine ⟨by fun_prop, ?_⟩
  have h1 := (iIndepFun_pi (μ := fun _ : Fin n => P) (X := fun _ x => x)
    fun _ => aemeasurable_id').indepFun hij
  have h2 := h1.map_prod_eq_prod_map_map (measurable_pi_apply i).aemeasurable
    (measurable_pi_apply j).aemeasurable
  rw [h2]
  congr 1
  · exact (measurePreserving_eval (fun _ : Fin n => P) i).map_eq
  · exact (measurePreserving_eval (fun _ : Fin n => P) j).map_eq

/-- Integrate out one coordinate first. -/
theorem pi_integral_zero {m : ℕ} (k : Fin (m+1)) {H : (Fin (m+1) → α) → ℝ}
    (h0 : ∀ᵐ r ∂(Measure.pi fun _ : Fin m => P),
      ∫ x, H (k.insertNth (α := fun _ => α) x r) ∂P = 0) :
    ∫ X, H X ∂(Measure.pi fun _ => P) = 0 := by
  rw [← ((measurePreserving_piFinSuccAbove (fun _ : Fin (m+1) => P) k).symm).integral_comp']
  by_cases hi : Integrable (fun z => H ((MeasurableEquiv.piFinSuccAbove (fun _ => α) k).symm z))
      (P.prod (Measure.pi fun _ : Fin m => P))
  · rw [integral_prod_symm _ hi]
    exact integral_eq_zero_of_ae h0
  · exact integral_undef hi

/-- A pair with an index k outside the other pair gives a product of mean zero. -/
theorem cross_zero {i j k l : Fin n} (hi : i ≠ k) (hj : j ≠ k) (hl : l ≠ k) (G : α → α → ℝ)
    (hW : ∀ᵐ y ∂P, ∫ x, W x y ∂P = 0) :
    ∫ X : Fin n → α, G (X i) (X j) * W (X k) (X l) ∂(Measure.pi fun _ => P) = 0 := by
  obtain _ | m := n
  · exact k.elim0
  obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hi
  obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hj
  obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hl
  refine pi_integral_zero k ?_
  filter_upwards [(Measure.quasiMeasurePreserving_eval (fun _ : Fin m => P) l).ae hW] with r hr
  simp only [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_same, integral_const_mul, hr,
    mul_zero]

/-- Integrability of a pair term, and its mean. -/
theorem pair_integrable (hL : Integrable (Function.uncurry W) (P.prod P))
    {i j : Fin n} (hij : i ≠ j) :
    Integrable (fun X : Fin n → α => W (X i) (X j)) (Measure.pi fun _ => P) :=
  (pair_law hij).integrable_comp_of_integrable hL

theorem pair_memLp (hL : MemLp (Function.uncurry W) 2 (P.prod P)) {i j : Fin n} (hij : i ≠ j) :
    MemLp (fun X : Fin n → α => W (X i) (X j)) 2 (Measure.pi fun _ => P) :=
  hL.comp_measurePreserving (pair_law hij)

theorem pair_sq (hL : MemLp (Function.uncurry W) 2 (P.prod P)) {i j : Fin n} (hij : i ≠ j) :
    ∫ X : Fin n → α, W (X i) (X j) ^ 2 ∂(Measure.pi fun _ => P) =
      ∫ z, W z.1 z.2 ^ 2 ∂(P.prod P) := by
  rw [← (pair_law (P := P) hij).map_eq, integral_map (by fun_prop)]
  rw [(pair_law hij).map_eq]
  exact hL.integrable_sq.aestronglyMeasurable

/-- The average of a centered kernel has mean zero. -/
theorem pairMean_integral (hL : Integrable (Function.uncurry W) (P.prod P))
    (h1 : ∀ᵐ y ∂P, ∫ x, W x y ∂P = 0) :
    Integrable (pairMean (n := n) W) (Measure.pi fun _ => P) ∧
      ∫ X : Fin n → α, pairMean W X ∂(Measure.pi fun _ => P) = 0 := by
  have hp (p : Fin n × Fin n) (hp : p ∈ (Finset.univ : Finset (Fin n)).offDiag) : p.1 ≠ p.2 :=
    (Finset.mem_offDiag.mp hp).2.2
  have hi := fun p hq => pair_integrable (P := P) hL (hp p hq)
  refine ⟨(integrable_finsetSum _ hi).div_const _, ?_⟩
  unfold pairMean
  rw [integral_div, integral_finsetSum _ hi, Finset.sum_eq_zero, zero_div]
  intro p hq
  have := cross_zero (P := P) (hp p hq).symm (hp p hq).symm (hp p hq).symm (fun _ _ => 1) h1
  simpa only [one_mul] using this

/-- Products of two pair terms: zero unless the pairs agree up to order, and never more than
the second moment of W. -/
theorem pair_mul_le (hL : MemLp (Function.uncurry W) 2 (P.prod P))
    (h1 : ∀ᵐ y ∂P, ∫ x, W x y ∂P = 0) (h2 : ∀ᵐ x ∂P, ∫ y, W x y ∂P = 0)
    {p q : Fin n × Fin n} (hp : p.1 ≠ p.2) (hq : q.1 ≠ q.2) :
    ∫ X : Fin n → α, W (X p.1) (X p.2) * W (X q.1) (X q.2) ∂(Measure.pi fun _ => P) ≤
      if q = p ∨ q = p.swap then ∫ z, W z.1 z.2 ^ 2 ∂(P.prod P) else 0 := by
  split_ifs with h
  · have hm : ∫ X : Fin n → α, W (X p.1) (X p.2) * W (X q.1) (X q.2) ∂(Measure.pi fun _ => P) ≤
        ∫ X : Fin n → α, (W (X p.1) (X p.2) ^ 2 + W (X q.1) (X q.2) ^ 2) / 2
          ∂(Measure.pi fun _ => P) := by
      refine integral_mono ((pair_memLp hL hp).integrable_mul (pair_memLp hL hq))
        (((pair_memLp hL hp).integrable_sq.add (pair_memLp hL hq).integrable_sq).div_const 2)
        fun X => ?_
      dsimp only
      linarith [two_mul_le_add_sq (W (X p.1) (X p.2)) (W (X q.1) (X q.2))]
    refine hm.trans_eq ?_
    rw [integral_div, integral_add (pair_memLp hL hp).integrable_sq
      (pair_memLp hL hq).integrable_sq, pair_sq hL hp, pair_sq hL hq]
    ring
  · obtain ⟨i, j⟩ := p
    obtain ⟨k, l⟩ := q
    simp only [Prod.mk.injEq, Prod.swap_prod_mk, not_or, not_and] at h hp hq
    by_cases hk : i ≠ k ∧ j ≠ k
    · exact (cross_zero hk.1 hk.2 (Ne.symm hq) W h1).le
    · have hl : i ≠ l ∧ j ≠ l := by
        by_contra hl
        have h3 := h.1
        have h4 := h.2
        by_cases ei : i = k
        · subst ei
          have : j = l := by by_contra hjl; exact hl ⟨hq, hjl⟩
          exact h3 rfl this.symm
        · have ej : j = k := by by_contra hjk; exact hk ⟨ei, hjk⟩
          subst ej
          have : i = l := by by_contra hil; exact hl ⟨hil, hq⟩
          exact h4 rfl this.symm
      exact (cross_zero (W := fun x y => W y x) hl.1 hl.2 hq W h2).le

/-- **Second moment of a pair average.** Both one-variable means of W vanish. -/
theorem pairMean_sq_le (hn : 2 ≤ n) (hL : MemLp (Function.uncurry W) 2 (P.prod P))
    (h1 : ∀ᵐ y ∂P, ∫ x, W x y ∂P = 0) (h2 : ∀ᵐ x ∂P, ∫ y, W x y ∂P = 0) :
    Integrable (fun X : Fin n → α => pairMean W X ^ 2) (Measure.pi fun _ => P) ∧
    ∫ X : Fin n → α, pairMean W X ^ 2 ∂(Measure.pi fun _ => P) ≤
      2 * (∫ z, W z.1 z.2 ^ 2 ∂(P.prod P)) / ((n:ℝ) * (n - 1)) := by
  classical
  set s := (Finset.univ : Finset (Fin n)).offDiag
  set V := ∫ z, W z.1 z.2 ^ 2 ∂(P.prod P)
  have hs (p) (hp : p ∈ s) : p.1 ≠ p.2 := (Finset.mem_offDiag.mp hp).2.2
  have hV : 0 ≤ V := integral_nonneg fun _ => sq_nonneg _
  have hi (p) (hp : p ∈ s) (q) (hq : q ∈ s) : Integrable
      (fun X : Fin n → α => W (X p.1) (X p.2) * W (X q.1) (X q.2)) (Measure.pi fun _ => P) :=
    (pair_memLp hL (hs p hp)).integrable_mul (pair_memLp hL (hs q hq))
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hN : 0 < (n:ℝ) * (n - 1) := mul_pos (by linarith) (by linarith)
  have hc : (s.card : ℝ) = (n:ℝ) * (n - 1) := by
    simp only [s, Finset.offDiag_card, Finset.card_univ, Fintype.card_fin]
    rw [Nat.cast_sub (Nat.le_mul_self n)]
    push_cast; ring
  have he (X : Fin n → α) : pairMean W X ^ 2 =
      (∑ p ∈ s, ∑ q ∈ s, W (X p.1) (X p.2) * W (X q.1) (X q.2)) / ((n:ℝ) * (n - 1)) ^ 2 := by
    rw [pairMean, div_pow, sq (∑ p ∈ _, _), Finset.sum_mul_sum]
  simp only [he]
  have hr (p) (hp : p ∈ s) := integrable_finsetSum s (hi p hp)
  refine ⟨(integrable_finsetSum _ hr).div_const _, ?_⟩
  rw [integral_div, integral_finsetSum _ hr]
  have hb : ∑ p ∈ s, ∫ X : Fin n → α, ∑ q ∈ s, W (X p.1) (X p.2) * W (X q.1) (X q.2)
      ∂(Measure.pi fun _ => P) ≤ ∑ p ∈ s, 2 * V := by
    refine Finset.sum_le_sum fun p hp => ?_
    rw [integral_finsetSum _ (hi p hp)]
    refine (Finset.sum_le_sum fun q hq => pair_mul_le hL h1 h2 (hs p hp) (hs q hq)).trans ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ hV
    have : (s.filter fun q => q = p ∨ q = p.swap) ⊆ {p, p.swap} := by
      intro q hq
      simpa using (Finset.mem_filter.mp hq).2
    exact_mod_cast (Finset.card_le_card this).trans Finset.card_le_two
  rw [Finset.sum_const, nsmul_eq_mul, hc] at hb
  rw [div_le_div_iff₀ (by positivity) hN]
  nlinarith [mul_le_mul_of_nonneg_right hb hN.le]

/-- The form used below: for n ≥ 2 the constant is 4 / n². -/
theorem pairMean_sq_le' (hn : 2 ≤ n) (hL : MemLp (Function.uncurry W) 2 (P.prod P))
    (h1 : ∀ᵐ y ∂P, ∫ x, W x y ∂P = 0) (h2 : ∀ᵐ x ∂P, ∫ y, W x y ∂P = 0) :
    ∫ X : Fin n → α, pairMean W X ^ 2 ∂(Measure.pi fun _ => P) ≤
      4 * (∫ z, W z.1 z.2 ^ 2 ∂(P.prod P)) / (n:ℝ) ^ 2 := by
  refine (pairMean_sq_le hn hL h1 h2).2.trans ?_
  have hV : 0 ≤ ∫ z, W z.1 z.2 ^ 2 ∂(P.prod P) := integral_nonneg fun _ => sq_nonneg _
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hN : 0 < (n:ℝ) * (n - 1) := mul_pos (by linarith) (by linarith)
  rw [div_le_div_iff₀ hN (by positivity)]
  have : (n:ℝ) ^ 2 ≤ 2 * ((n:ℝ) * (n - 1)) := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left this hV]

/-! ### Means of one variable -/

theorem coord_integrable (hh : Integrable h P) (i : Fin n) :
    Integrable (fun X : Fin n → α => h (X i)) (Measure.pi fun _ => P) :=
  (measurePreserving_eval (fun _ : Fin n => P) i).integrable_comp_of_integrable hh

theorem coord_integral (hh : Integrable h P) (i : Fin n) :
    ∫ X : Fin n → α, h (X i) ∂(Measure.pi fun _ => P) = ∫ t, h t ∂P := by
  have h1 := measurePreserving_eval (fun _ : Fin n => P) i
  have h2 : AEStronglyMeasurable h ((Measure.pi fun _ : Fin n => P).map (Function.eval i)) := by
    rw [h1.map_eq]; exact hh.aestronglyMeasurable
  have h3 := integral_map h1.measurable.aemeasurable h2
  rw [h1.map_eq] at h3
  exact h3.symm

theorem mean_integral (hn : 0 < n) (hh : Integrable h P) :
    Integrable (fun X : Fin n → α => (∑ i, h (X i)) / n) (Measure.pi fun _ => P) ∧
      ∫ X : Fin n → α, (∑ i, h (X i)) / n ∂(Measure.pi fun _ => P) = ∫ t, h t ∂P := by
  refine ⟨(integrable_finsetSum _ fun i _ => coord_integrable hh i).div_const _, ?_⟩
  rw [integral_div, integral_finsetSum _ fun i _ => coord_integrable hh i]
  simp only [coord_integral hh, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  field_simp

theorem devMean_integral (hn : 0 < n) (hh : Integrable h P) :
    Integrable (devMean (n := n) P h) (Measure.pi fun _ => P) ∧
      ∫ X : Fin n → α, devMean P h X ∂(Measure.pi fun _ => P) = 0 := by
  obtain ⟨h1, h2⟩ := mean_integral (n := n) hn hh
  refine ⟨h1.sub (integrable_const _), ?_⟩
  unfold devMean
  rw [integral_sub h1 (integrable_const _), h2]
  simp

/-- The variance of a sample mean. -/
theorem devMean_sq_le (hn : 0 < n) (hh : MemLp h 2 P) :
    Integrable (fun X : Fin n → α => devMean P h X ^ 2) (Measure.pi fun _ => P) ∧
    ∫ X : Fin n → α, devMean P h X ^ 2 ∂(Measure.pi fun _ => P) ≤ (∫ t, h t ^ 2 ∂P) / n := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hi : Integrable h P := hh.integrable one_le_two
  have hm (i : Fin n) : MemLp (fun X : Fin n → α => h (X i)) 2 (Measure.pi fun _ => P) :=
    hh.comp_measurePreserving (measurePreserving_eval (fun _ : Fin n => P) i)
  have hS : MemLp (∑ i, fun X : Fin n → α => h (X i)) 2 (Measure.pi fun _ => P) :=
    memLp_finsetSum' _ fun i _ => hm i
  have hE : ∫ X : Fin n → α, (∑ i, fun X : Fin n → α => h (X i)) X ∂(Measure.pi fun _ => P) =
      n * ∫ t, h t ∂P := by
    simp only [Finset.sum_apply]
    rw [integral_finsetSum _ fun i _ => coord_integrable hi i]
    simp [coord_integral hi]
  have he (X : Fin n → α) : devMean P h X ^ 2 =
      ((∑ i, fun X : Fin n → α => h (X i)) X - n * ∫ t, h t ∂P) ^ 2 / (n:ℝ) ^ 2 := by
    rw [devMean, ← div_pow, Finset.sum_apply]
    congr 1
    field_simp
  simp only [he]
  refine ⟨((hS.sub (memLp_const _)).integrable_sq).div_const _, ?_⟩
  have hv := variance_sum_pi (μ := fun _ : Fin n => P) (X := fun _ => h) fun _ => hh
  rw [variance_eq_integral hS.aestronglyMeasurable.aemeasurable, hE] at hv
  rw [integral_div, hv]
  have h3 : Var[h; P] ≤ ∫ t, h t ^ 2 ∂P := by
    rw [variance_eq_sub hh]
    simp only [Pi.pow_apply]
    linarith [sq_nonneg (∫ t, h t ∂P)]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [div_le_div_iff₀ (by positivity) hn']
  nlinarith [mul_le_mul_of_nonneg_left h3 (by positivity : (0:ℝ) ≤ (n:ℝ) ^ 2)]

end OracleCount.GeneralPilot
