module

public import Budget.Defs
import Mathlib.Tactic

/-! # Redrawing the observations of one cell

The observations in a set I are replaced by fresh observations from the conditional law on I. The
new sample has the law of the old one. So a lower bound for the probability over the fresh
observations gives a lower bound for the probability of an event, without conditional laws. -/

open MeasureTheory ProbabilityTheory Set Filter
noncomputable section
@[expose] public section
namespace OracleCount.Budget

variable {n : ℕ} {I : Set ℝ} {μ : Measure ℝ}

open Classical in
/-- The observations of X in I are replaced by those of Z. -/
def redraw (I : Set ℝ) (X Z : Fin n → ℝ) (i : Fin n) : ℝ := if X i ∈ I then Z i else X i

theorem redraw_of_mem {X Z : Fin n → ℝ} {i : Fin n} (h : X i ∈ I) : redraw I X Z i = Z i :=
  ite_eq_left h

theorem redraw_of_notMem {X Z : Fin n → ℝ} {i : Fin n} (h : X i ∉ I) : redraw I X Z i = X i :=
  ite_eq_right h

theorem redraw_measurable (hI : MeasurableSet I) :
    Measurable fun p : (Fin n → ℝ) × (Fin n → ℝ) => redraw I p.1 p.2 := by
  refine measurable_pi_iff.2 fun i => ?_
  unfold redraw
  exact Measurable.ite (measurableSet_preimage (by fun_prop) hI) (by fun_prop) (by fun_prop)

/-- One observation. -/
theorem redraw_one [IsProbabilityMeasure μ] (hI : MeasurableSet I) (h0 : μ I ≠ 0) :
    MeasurePreserving (fun p : ℝ × ℝ => open Classical in if p.1 ∈ I then p.2 else p.1)
      (μ.prod (μ[|I])) μ := by
  classical
  have := cond_isProbabilityMeasure h0
  have hm : Measurable (fun p : ℝ × ℝ => if p.1 ∈ I then p.2 else p.1) :=
    Measurable.ite (measurableSet_preimage measurable_fst hI) measurable_snd measurable_fst
  refine ⟨by convert hm, ?_⟩
  ext A hA
  rw [Measure.map_apply (by convert hm) hA]
  have h1 : (fun p : ℝ × ℝ => if p.1 ∈ I then p.2 else p.1) ⁻¹' A =
      I ×ˢ A ∪ (A \ I) ×ˢ univ := by
    ext ⟨x, z⟩
    by_cases hx : x ∈ I <;> simp [hx]
  have h2 : Disjoint (I ×ˢ A) ((A \ I) ×ˢ (univ : Set ℝ)) :=
    Set.disjoint_left.mpr fun p hp hp' => hp'.1.2 hp.1
  have h3 : μ I * (μ[|I]) A = μ (A ∩ I) := by
    rw [cond_apply hI, ← mul_assoc, ENNReal.mul_inv_cancel h0 (measure_ne_top _ _), one_mul,
      inter_comm]
  convert_to (μ.prod (μ[|I])) (I ×ˢ A ∪ (A \ I) ×ˢ univ) = μ A
  · rw [← h1]
  rw [measure_union h2 ((hA.diff hI).prod .univ), Measure.prod_prod, Measure.prod_prod,
    measure_univ, mul_one, h3, measure_inter_add_sdiff _ hI]

/-- The redrawn sample has the law of the sample. -/
theorem redraw_law [IsProbabilityMeasure μ] (hI : MeasurableSet I) (h0 : μ I ≠ 0) (n : ℕ) :
    MeasurePreserving (fun p : (Fin n → ℝ) × (Fin n → ℝ) => redraw I p.1 p.2)
      ((iidLaw μ n).prod (iidLaw (μ[|I]) n)) (iidLaw μ n) := by
  classical
  have := cond_isProbabilityMeasure h0
  have h1 := (measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin n) (fun _ => μ)
    (fun _ => μ[|I])).symm
  have h2 := measurePreserving_pi (fun _ : Fin n => μ.prod (μ[|I])) (fun _ : Fin n => μ)
    fun _ => redraw_one hI h0
  exact h2.comp h1

/-- **The redrawing bound.** If each X in A has a redrawn sample in C with probability at least p,
then P(A) is at most P(C)/p. The set A need not be measurable. -/
theorem redraw_bound [IsProbabilityMeasure μ] (hI : MeasurableSet I) (h0 : μ I ≠ 0) {n : ℕ}
    {A C : Set (Fin n → ℝ)} (hC : MeasurableSet C) {p : ℝ} (hp : 0 < p)
    (h : ∀ X ∈ A, p ≤ (iidLaw (μ[|I]) n).real {Z | redraw I X Z ∈ C}) :
    ∃ A', MeasurableSet A' ∧ A ⊆ A' ∧ p * (iidLaw μ n).real A' ≤ (iidLaw μ n).real C := by
  have := cond_isProbabilityMeasure h0
  have hpre := redraw_measurable (n := n) hI hC
  let k (X : Fin n → ℝ) := (iidLaw (μ[|I]) n) (Prod.mk X ⁻¹'
    ((fun p : (Fin n → ℝ) × (Fin n → ℝ) => redraw I p.1 p.2) ⁻¹' C))
  have hk : Measurable k := measurable_measure_prodMk_left hpre
  refine ⟨{X | ENNReal.ofReal p ≤ k X}, measurableSet_le measurable_const hk, fun X hX => ?_, ?_⟩
  · exact ENNReal.ofReal_le_of_le_toReal (h X hX)
  · have h1 : (iidLaw μ n) C = ∫⁻ X, k X ∂iidLaw μ n := by
      rw [← (redraw_law hI h0 n).measure_preimage hC.nullMeasurableSet, Measure.prod_apply hpre]
    have h2 := mul_meas_ge_le_lintegral₀ (μ := iidLaw μ n) hk.aemeasurable (ENNReal.ofReal p)
    rw [← h1] at h2
    have h3 := ENNReal.toReal_mono (measure_ne_top _ _) h2
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hp.le] at h3

end OracleCount.Budget
