module

public import RegularSecond.Maxima.Interface

/-! # The second moment bound for a union of events -/

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Maxima

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Cauchy and Schwarz for the number of events that occur. If every event has probability at least
p, every pair at most r, and $\#\iota\,p\ge\frac12$, then the union has probability at least
$(2+r/p^2)^{-1}$. -/
theorem second_moment {S : ι → Set Ω} (hS : ∀ i, MeasurableSet (S i)) {p r : ℝ} (hp : 0 < p)
    (hr : 0 ≤ r) (h1 : ∀ i, p ≤ P.real (S i)) (h2 : ∀ i j, i ≠ j → P.real (S i ∩ S j) ≤ r)
    (hN : 1/2 ≤ Fintype.card ι * p) : 1 ≤ (2 + r / p ^ 2) * P.real (⋃ i, S i) := by
  classical
  set f : Ω → ℝ := fun w => ∑ i, (S i).indicator 1 w
  set T := ∑ i, P.real (S i)
  set U := ⋃ i, S i
  have hU : MeasurableSet U := MeasurableSet.iUnion hS
  have ii (A : Set Ω) (hA : MeasurableSet A) : Integrable (A.indicator (1 : Ω → ℝ)) P :=
    (integrable_const (1:ℝ)).indicator hA
  have hT : ∫ w, f w ∂P = T := by
    rw [integral_finsetSum _ fun i _ => ii _ (hS i)]
    exact Finset.sum_congr rfl fun i _ => integral_indicator_one (hS i)
  have hNp : Fintype.card ι * p ≤ T := by
    have := Finset.card_nsmul_le_sum Finset.univ (fun i => P.real (S i)) p fun i _ => h1 i
    simpa using this
  have hf2 (w : Ω) : f w ^ 2 = ∑ i, ∑ j, (S i ∩ S j).indicator (1 : Ω → ℝ) w := by
    simp only [f, pow_two, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases a : w ∈ S i <;> by_cases b : w ∈ S j <;> simp [a, b]
  have if2 : Integrable (fun w => f w ^ 2) P := by
    simp_rw [hf2]
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      ii _ ((hS i).inter (hS j))
  have hF : ∫ w, f w ^ 2 ∂P ≤ T + (Fintype.card ι) ^ 2 * r := by
    simp_rw [hf2]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      ii _ ((hS i).inter (hS j))]
    have hi (i : ι) : ∫ w, ∑ j, (S i ∩ S j).indicator (1 : Ω → ℝ) w ∂P ≤
        P.real (S i) + Fintype.card ι * r := by
      rw [integral_finsetSum _ fun j _ => ii _ ((hS i).inter (hS j))]
      have : ∀ j, ∫ w, (S i ∩ S j).indicator (1 : Ω → ℝ) w ∂P ≤
          (if i = j then P.real (S i) else 0) + r := fun j => by
        rw [integral_indicator_one ((hS i).inter (hS j))]
        by_cases h : i = j
        · subst h; simp [hr]
        · simpa [h] using h2 i j h
      refine (Finset.sum_le_sum fun j _ => this j).trans (le_of_eq ?_)
      simp [Finset.sum_add_distrib]
    refine (Finset.sum_le_sum fun i _ => hi i).trans (le_of_eq ?_)
    simp [Finset.sum_add_distrib, T]; ring
  -- (t f - 1_U)² ≥ 0 with f = f 1_U
  have hc : T ^ 2 ≤ (∫ w, f w ^ 2 ∂P) * P.real U := by
    have hq (t : ℝ) : 0 ≤ (∫ w, f w ^ 2 ∂P) * (t * t) + (-2 * T) * t + P.real U := by
      have e (w : Ω) : 0 ≤ t ^ 2 * f w ^ 2 + (-2 * t) * f w + U.indicator 1 w := by
        by_cases h : w ∈ U
        · rw [indicator_of_mem h, Pi.one_apply]; nlinarith [sq_nonneg (t * f w - 1)]
        · have : f w = 0 := Finset.sum_eq_zero fun i _ =>
            indicator_of_notMem (fun hw => h (mem_iUnion.2 ⟨i, hw⟩)) _
          simp [this, h]
      have hif : Integrable f P := integrable_finsetSum _ fun i _ => ii _ (hS i)
      have := integral_nonneg (μ := P)
        (f := fun w => t ^ 2 * f w ^ 2 + (-2 * t) * f w + U.indicator 1 w) e
      have i1 : Integrable (fun w => t ^ 2 * f w ^ 2 + (-2 * t) * f w) P :=
        (if2.const_mul _).add (hif.const_mul _)
      rw [integral_add i1 (ii U hU),
        integral_add (if2.const_mul _) (hif.const_mul _), integral_const_mul, integral_const_mul,
        integral_indicator_one hU, hT] at this
      linarith
    have := discrim_le_zero hq
    rw [discrim] at this
    linarith
  have hT0 : 1/2 ≤ T := hN.trans hNp
  have hu0 : 0 ≤ P.real U := measureReal_nonneg
  have hF' : T + (Fintype.card ι) ^ 2 * r ≤ (2 + r / p ^ 2) * T ^ 2 := by
    have a1 : T ≤ 2 * T ^ 2 := by nlinarith
    have a2 : (Fintype.card ι) ^ 2 * r = r / p ^ 2 * (Fintype.card ι * p) ^ 2 := by field_simp
    have a3 : (Fintype.card ι * p) ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ (by positivity) hNp 2
    have := mul_le_mul_of_nonneg_left a3 (show 0 ≤ r / p ^ 2 by positivity)
    rw [a2]; linarith
  have hT2 : 0 < T ^ 2 := by positivity
  have := hc.trans (mul_le_mul_of_nonneg_right (hF.trans hF') hu0)
  nlinarith

end OracleCount.RegularSecond.Maxima
