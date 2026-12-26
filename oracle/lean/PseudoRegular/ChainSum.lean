module

public import PseudoRegular.ChainRows
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

open Finset
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

variable {k : ℕ}

private theorem basis_sum {A : Finset (Fin (k+1) → ℤ)} {S : Finset ℤ}
    {f : ℤ → ℝ} (hf : ∀ z, 0 ≤ f z)
    {b : (Fin (k+1) → ℤ) → Fin (k+1) → ℤ} (hi : Function.Injective b)
    (h : ∀ x ∈ A, ∀ i, b x i ∈ S) :
    (∑ x ∈ A, ∏ i, f (b x i)) ≤ (∑ z ∈ S, f z)^(k+1) := by
  let g := fun y : Fin (k+1) → ℤ => ∏ i, f (y i)
  have hs : A.image b ⊆ Fintype.piFinset (fun _ => S) := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact Fintype.mem_piFinset.mpr (h x hx)
  calc
    _ = ∑ y ∈ A.image b, g y := (sum_image hi.injOn).symm
    _ ≤ ∑ y ∈ Fintype.piFinset (fun _ => S), g y :=
      sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => prod_nonneg fun _ _ => hf _)
    _ = _ := by
      unfold g
      rw [sum_prod_piFinset S (fun _ : Fin (k+1) => f), prod_const, card_univ, Fintype.card_fin]

private theorem split_sum {A : Finset (Fin (k+1) → ℤ)} {S : Finset ℤ}
    {f g : ℤ → ℝ} (hg : ∀ z, 0 ≤ g z)
    (h : ∀ x ∈ A, ∀ r, chainRow x r ∈ S)
    (hs : ∀ x ∈ A, (∏ j, f (chainRow x j)) ≤
      ∑ r : ChainRow k, ((∏ i, g (chainA r x i)) + (∏ i, g (chainB r x i)))) :
    (∑ x ∈ A, ∏ j, f (chainRow x j)) ≤
      ((2*k+1:ℕ):ℝ) * (2 * (∑ z ∈ S, g z)^(k+1)) := by
  apply (sum_le_sum hs).trans
  rw [sum_comm]
  have he : ∀ r : ChainRow k, (∑ x ∈ A, ((∏ i, g (chainA r x i)) +
      (∏ i, g (chainB r x i)))) ≤ 2 * (∑ z ∈ S, g z)^(k+1) := by
    intro r
    rw [sum_add_distrib,two_mul]
    refine add_le_add (basis_sum hg (chainA_injective r) ?_) (basis_sum hg (chainB_injective r) ?_)
    · intro x hx i
      unfold chainA
      split
      · exact h x hx r
      · exact h x hx (.inl i)
    · intro x hx i
      cases i using Fin.cases with
      | zero => exact h x hx (.inl (chainAnchor r))
      | succ i => simpa [chainB] using h x hx (.inr i)
  apply (sum_le_sum (fun r _ => he r)).trans
  rw [sum_const,card_univ,chainRow_card,nsmul_eq_mul]

private def intSpan (M : ℕ) : Finset ℤ :=
  ((range (M+1)).image fun i : ℕ => (i:ℤ)) ∪ ((range (M+1)).image fun i : ℕ => -(i:ℤ))

private theorem mem_span {z : ℤ} {M : ℕ} (h : z.natAbs ≤ M) : z ∈ intSpan M := by
  have hh : z.natAbs ∈ range (M+1) := mem_range.mpr (by omega)
  by_cases h0 : 0 ≤ z
  · exact mem_union.mpr (.inl (mem_image.mpr ⟨z.natAbs,hh,by omega⟩))
  · exact mem_union.mpr (.inr (mem_image.mpr ⟨z.natAbs,hh,by omega⟩))

private theorem intSpan_sum (M : ℕ) (p : ℝ) :
    (∑ z ∈ intSpan M, ((z.natAbs:ℝ)+1)^p) ≤
    2 * ∑ i ∈ range (M+1), ((i:ℝ)+1)^p := by
  unfold intSpan
  refine (le_add_of_nonneg_right (sum_nonneg (s :=
    ((range (M+1)).image fun i : ℕ => (i:ℤ)) ∩ ((range (M+1)).image fun i : ℕ => -(i:ℤ)))
    (f := fun z => ((z.natAbs:ℝ)+1)^p) (fun _ _ => by positivity))).trans ?_
  rw [sum_union_inter]
  rw [sum_image (show Function.Injective (fun i : ℕ => (i:ℤ)) from by
    intro i j h; simpa using h).injOn, sum_image (show Function.Injective
    (fun i : ℕ => -(i:ℤ)) from by intro i j h; simpa using h).injOn]
  simp [two_mul]

private theorem span_bound (M : ℕ) {p : ℝ} (hp : -1 < p) (hq : p ≤ 0) :
    (∑ z ∈ intSpan M, ((z.natAbs:ℝ)+1)^p) ≤
    2 * (((M:ℝ)+1)^(p+1) / (p+1)) := by
  apply (intSpan_sum M p).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have ha : AntitoneOn (fun x : ℝ => x ^ p) (Set.Ioc 0 (0 + ((M+1:ℕ):ℝ))) :=
    fun _ hx _ _ hxy => Real.rpow_le_rpow_of_nonpos hx.1 hxy hq
  have hi := ha.sum_le_integral_of_integrableOn
    ((intervalIntegrable_iff_integrableOn_Icc_of_le (by positivity)).mp
      (intervalIntegral.intervalIntegrable_rpow' hp))
  rw [integral_rpow (Or.inl hp), Real.zero_rpow (by linarith : p+1 ≠ 0)] at hi
  simpa using hi

private theorem span_log (M : ℕ) :
    (∑ z ∈ intSpan M, ((z.natAbs:ℝ)+1)^(-1:ℝ)) ≤
    2 * (1 + Real.log (M+1:ℝ)) := by
  apply (intSpan_sum M _).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  simpa [harmonic, Rat.cast_sum, Real.rpow_neg_one] using harmonic_le_one_add_log (M+1)

/-- The product of inverse square roots for an integer tuple of differences. -/
def chainWeight (x : Fin (k+1) → ℤ) :=
  ∏ r, (((chainRow x r).natAbs:ℝ)+1)^(-(1/2):ℝ)

theorem chainWeight_nonneg (x : Fin (k+1) → ℤ) : 0 ≤ chainWeight x :=
  prod_nonneg fun _ _ => by positivity

/-- The shared-coordinate part costs at most a power of the logarithm. -/
theorem chain_conflict_bound (A : Finset (Fin (k+1) → ℤ)) (M : ℕ)
    (h : ∀ x ∈ A, ∀ r, (chainRow x r).natAbs ≤ M)
    (hz : ∀ x ∈ A, ∃ r, chainRow x r = 0) :
    (∑ x ∈ A, chainWeight x) ≤ ((2*k+1:ℕ):ℝ) *
      (2 * (2 * (1 + Real.log (M+1:ℝ)))^(k+1)) := by
  let f := fun z : ℤ => ((z.natAbs:ℝ)+1)^(-(1/2):ℝ)
  let g := fun z : ℤ => ((z.natAbs:ℝ)+1)^(-1:ℝ)
  have he (z : ℤ) : f z ^ 2 = g z := by
    unfold f g
    rw [← Real.rpow_mul_natCast (by positivity)]
    norm_num
  have hg (z : ℤ) : 0 ≤ g z := by unfold g; positivity
  apply le_trans (split_sum (f := f) hg (fun x hx r => mem_span (h x hx r)) ?_)
  · gcongr
    exact span_log M
  · intro x hx
    obtain ⟨r,hr⟩ := hz x hx
    have ht := chain_split_zero f (by simp [f]) x hr
    simp_rw [he] at ht
    exact ht.trans (single_le_sum (f := fun r =>
      (∏ i, g (chainA r x i)) + ∏ i, g (chainB r x i))
      (fun _ _ => add_nonneg (prod_nonneg fun _ _ => hg _) (prod_nonneg fun _ _ => hg _))
      (mem_univ r))

/-- Summing over all tuples costs only a square root, uniformly in the
lattice cutoff. The exponent is independent of the length of the chain. -/
theorem chain_weight_bound (A : Finset (Fin (k+1) → ℤ)) (M : ℕ)
    (h : ∀ x ∈ A, ∀ r, (chainRow x r).natAbs ≤ M) :
    (∑ x ∈ A, chainWeight x) ≤ ((2*k+1:ℕ):ℝ) *
      (2 * (2 * (2*k+2:ℝ))^(k+1)) * Real.sqrt (M+1:ℝ) := by
  let p := -(2*k+1:ℝ)/(2*k+2:ℝ)
  have hp : -1 < p := by unfold p; rw [lt_div_iff₀ (by positivity)]; linarith
  have hq : p ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  let f := fun z : ℤ => ((z.natAbs:ℝ)+1)^(-(1/2):ℝ)
  let g := fun z : ℤ => ((z.natAbs:ℝ)+1)^p
  have he (z : ℤ) : g z ^ (2*k+2) = f z ^ (2*(2*k+1)) := by
    unfold f g
    rw [← Real.rpow_mul_natCast (by positivity), ← Real.rpow_mul_natCast (by positivity)]
    congr 1
    push_cast
    unfold p
    field_simp
  have hg (z : ℤ) : 0 ≤ g z := by unfold g; positivity
  have hf (z : ℤ) : 0 ≤ f z := by unfold f; positivity
  apply le_trans (split_sum hg (fun x hx r => mem_span (h x hx r))
    (fun x _ => chain_split f g hf hg he x))
  have hg' : (∑ z ∈ intSpan M, g z)^(k+1) ≤
      (2 * (2*k+2:ℝ))^(k+1) * Real.sqrt (M+1:ℝ) := by
    apply (pow_le_pow_left₀ (sum_nonneg fun _ _ => hg _) (span_bound M hp hq) (k+1)).trans
    have hp' : p + 1 = (2*k+2:ℝ)⁻¹ := by unfold p; field_simp; ring
    have ha : ((2*k+2:ℝ)⁻¹ * ((k+1:ℕ):ℝ)) = 1/2 := by push_cast; field_simp
    rw [hp',div_inv_eq_mul, mul_comm _ (2*k+2:ℝ), ← mul_assoc,mul_pow,
      ← Real.rpow_mul_natCast (by positivity), ha, Real.sqrt_eq_rpow]
  rw [mul_assoc, mul_assoc]
  gcongr

end OracleCount.PseudoRegular
