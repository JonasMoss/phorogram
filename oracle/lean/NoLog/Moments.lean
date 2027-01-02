import PrunedTree.Tail
import SampleTree.Density.Halves

/-! # Moments of the counts in two disjoint sets

N is the number of observations in both sets, D the difference of the two counts. -/

open Set MeasureTheory ProbabilityTheory
noncomputable section
namespace NoLog
open OracleCount OracleCount.TailCounts SampleTree
variable {n : ℕ} {ν : Measure ℝ} [IsProbabilityMeasure ν] {A B : Set ℝ}

lemma bd_hits (hA : MeasurableSet A) : Bd fun X : Fin n → ℝ => hits X A :=
  ⟨measurable_hits hA, n, fun X => by rw [abs_of_nonneg (hits_nonneg X A)]; exact hits_le X A⟩

/-- The joint exponential moment. -/
theorem two_moment (hA : MeasurableSet A) (hB : MeasurableSet B) (hd : Disjoint A B) (p q : ℝ) :
    ∫ X : Fin n → ℝ, Real.exp (p * hits X A + q * hits X B) ∂sampleLaw n ν ≤
      Real.exp ((Real.exp p - 1) * (n * ν.real A) + (Real.exp q - 1) * (n * ν.real B)) := by
  let g : ℝ → ℝ := fun x => 1 + (Real.exp p - 1) * A.indicator (fun _ => (1:ℝ)) x +
    (Real.exp q - 1) * B.indicator (fun _ => (1:ℝ)) x
  have hg : ∀ x, Real.exp (p * A.indicator (fun _ => (1:ℝ)) x + q * B.indicator (fun _ => (1:ℝ)) x) = g x := fun x => by
    by_cases hx : x ∈ A
    · have := disjoint_left.1 hd hx; simp [g, hx, this]
    · by_cases hy : x ∈ B <;> simp [g, hx, hy]
  have e : (fun X : Fin n → ℝ => Real.exp (p * hits X A + q * hits X B)) = fun X => ∏ k, g (X k) := by
    funext X
    rw [TailCounts.hits, TailCounts.hits, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Real.exp_sum]
    exact Finset.prod_congr rfl fun k _ => hg _
  have iA : Integrable (A.indicator fun _ => (1:ℝ)) ν := (integrable_const 1).indicator hA
  have iB : Integrable (B.indicator fun _ => (1:ℝ)) ν := (integrable_const 1).indicator hB
  have i1 : Integrable (fun x => 1 + (Real.exp p - 1) * A.indicator (fun _ => (1:ℝ)) x) ν :=
    (integrable_const 1).add (iA.const_mul _)
  have gm : ∫ x, g x ∂ν = 1 + ((Real.exp p - 1) * ν.real A + (Real.exp q - 1) * ν.real B) := by
    rw [integral_add i1 (iB.const_mul _), integral_add (integrable_const 1) (iA.const_mul _), integral_const_mul,
      integral_const_mul, integral_indicator hA, integral_indicator hB]
    simp; ring
  rw [e, integral_fintype_prod_eq_pow g, gm, Fintype.card_fin]
  have h0 : 0 ≤ 1 + ((Real.exp p - 1) * ν.real A + (Real.exp q - 1) * ν.real B) := by
    rw [← gm]; exact integral_nonneg fun x => by rw [← hg]; exact (Real.exp_pos _).le
  have h1 := Real.add_one_le_exp ((Real.exp p - 1) * ν.real A + (Real.exp q - 1) * ν.real B)
  rw [add_comm] at h1
  refine (pow_le_pow_left₀ h0 h1 n).trans_eq ?_
  rw [← Real.exp_natCast_mul]; congr 1; ring

/-- The variance of a linear combination of the two counts. -/
theorem two_var (hA : MeasurableSet A) (hB : MeasurableSet B) (hd : Disjoint A B) {c : ℝ} (hc : c^2 = 1) :
    ∫ X : Fin n → ℝ, (hits X A + c * hits X B - (n * ν.real A + c * (n * ν.real B)))^2 ∂sampleLaw n ν ≤
      n * ν.real A + n * ν.real B := by
  let h : ℝ → ℝ := fun x => A.indicator (fun _ => (1:ℝ)) x + c * B.indicator (fun _ => (1:ℝ)) x
  have iA : Integrable (A.indicator fun _ => (1:ℝ)) ν := (integrable_const 1).indicator hA
  have iB : Integrable (B.indicator fun _ => (1:ℝ)) ν := (integrable_const 1).indicator hB
  have hm : Measurable h := (measurable_const.indicator hA).add ((measurable_const.indicator hB).const_mul c)
  have hsq : ∀ x, h x ^ 2 = A.indicator (fun _ => (1:ℝ)) x + B.indicator (fun _ => (1:ℝ)) x := fun x => by
    by_cases hx : x ∈ A
    · have := disjoint_left.1 hd hx; simp [h, hx, this]
    · by_cases hy : x ∈ B <;> simp [h, hx, hy, hc]
  have l2 : MemLp h 2 ν := (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2 (by
    simp only [hsq]; exact iA.add iB)
  have hv := variance_sum_pi (μ := fun _ : Fin n => ν) (X := fun _ => h) fun _ => l2
  have e : (∑ i, fun X : Fin n → ℝ => h (X i)) = fun X => hits X A + c * hits X B := by
    funext X; simp only [Finset.sum_apply, h, TailCounts.hits, Finset.sum_add_distrib, Finset.mul_sum]
  rw [e] at hv
  have bA := bd_hits (n := n) hA; have bB := bd_hits (n := n) hB
  have hmean : ∫ X : Fin n → ℝ, (hits X A + c * hits X B) ∂sampleLaw n ν = n * ν.real A + c * (n * ν.real B) := by
    rw [integral_add (bA.integrable _) ((bB.smul c).integrable _), integral_const_mul, integral_hits ν hA, integral_hits ν hB]
  have h1 := variance_eq_integral (μ := sampleLaw n ν) (bA.add (bB.smul c)).1.aemeasurable
  rw [hmean] at h1
  rw [← h1]
  change variance _ (Measure.pi _) ≤ _
  rw [hv, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_add]
  refine mul_le_mul_of_nonneg_left ((variance_le_expectation_sq hm.aestronglyMeasurable).trans_eq ?_) (Nat.cast_nonneg n)
  change ∫ x, h x ^ 2 ∂ν = _
  simp only [hsq]
  rw [integral_add iA iB, integral_indicator hA, integral_indicator hB]; simp

/-- The second moment of the whole count. -/
theorem two_sq (hA : MeasurableSet A) (hB : MeasurableSet B) (hd : Disjoint A B) {x : ℝ}
    (hx : x = n * ν.real A + n * ν.real B) :
    ∫ X : Fin n → ℝ, (hits X A + hits X B)^2 ∂sampleLaw n ν ≤ x + x^2 := by
  have h := two_var (n := n) (ν := ν) hA hB hd (c := 1) (by norm_num)
  simp only [one_mul] at h
  rw [← hx] at h
  have bA := bd_hits (n := n) hA; have bB := bd_hits (n := n) hB
  have bN := bA.add bB
  have hmean : ∫ X : Fin n → ℝ, (hits X A + hits X B) ∂sampleLaw n ν = x := by
    rw [integral_add (bA.integrable _) (bB.integrable _), integral_hits ν hA, integral_hits ν hB, hx]
  have e : ∀ X : Fin n → ℝ, (hits X A + hits X B)^2 = (hits X A + hits X B - x)^2 + (2 * x * (hits X A + hits X B) - x^2) :=
    fun X => by ring
  simp only [e]
  rw [integral_add ((bN.sub (.const x)).sq.integrable _) (((bN.smul (2*x)).sub (.const (x^2))).integrable _),
    integral_sub ((bN.smul (2*x)).integrable _) (integrable_const _), integral_const_mul, hmean]
  simp; linarith

end NoLog
