module

public import RegularSecond.LineFormula.Atoms
public import HaarRisk.PaperKmt

/-! # The coupling with a normal vector, for any law without atoms

An event about the numbers of observations up to finitely many cut points is at most as likely as an
event for the Gaussian version, if it forces the latter within C log n + x, up to $Ce^{-cx}$. -/

open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.LineFormula

variable {n : ℕ}

/-- The centred number of observations up to s. -/
def ecd (ν : Measure ℝ) (P : Finset ℝ) (X : Fin n → ℝ) (s : P) : ℝ :=
  (∑ i, if X i ≤ s then (1:ℝ) else 0) - n * cd ν s

theorem measurable_ecd (ν : Measure ℝ) (P : Finset ℝ) :
    Measurable fun X : Fin n → ℝ => ecd ν P X := by
  refine Measurable.of_eval fun s => (Finset.measurable_sum _ fun i _ => ?_).sub_const _
  exact Measurable.ite (measurableSet_le (measurable_pi_apply i) measurable_const)
    measurable_const measurable_const

theorem measurable_gcd (ν : Measure ℝ) (P : Finset ℝ) (n : ℕ) : Measurable (gcd' ν P n) :=
  Measurable.of_eval fun s => by unfold gcd'; fun_prop

theorem couple : ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧ ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν]
    [NullSingletonClass ν] (P : Finset ℝ) {n : ℕ}, 0 < n → ∀ x : ℝ, 0 ≤ x →
    ∀ E S : Set (P → ℝ), MeasurableSet E → MeasurableSet S →
    (∀ z ∈ E, ∀ H : P → ℝ, (∀ s, |z s - H s| ≤ C * log n + x) → H ∈ S) →
    iidLaw ν n {X | ecd ν P X ∈ E} ≤
      ENNReal.ofReal (C * exp (-c * x)) + normalLaw (Finset P) (gcd' ν P n ⁻¹' S) := by
  obtain ⟨C, c, hC, hc, h⟩ := HaarRisk.exists_uniformKMT
  refine ⟨C, c, hC, hc, fun ν _ _ P n hn x hx E S hE hS hES => ?_⟩
  obtain ⟨Ω, _, μ, _, U, B, D, hU, hB, hD, hpos, hdiff, ht⟩ := h n hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hF : MeasurePreserving (fun (X : Fin n → ℝ) i => cd ν (X i)) (iidLaw ν n)
      (iidLaw uniformTime n) := measurePreserving_pi _ _ fun _ => cd_law ν
  -- the counts are functions of the uniform sample
  let q (u : Fin n → ℝ) (s : P) : ℝ := (∑ i, if u i < cd ν s then (1:ℝ) else 0) - n * cd ν s
  have hq : Measurable q := by
    refine Measurable.of_eval fun s => (Finset.measurable_sum _ fun i _ => ?_).sub_const _
    exact Measurable.ite (measurableSet_lt (measurable_pi_apply i) measurable_const)
      measurable_const measurable_const
  have hne : ∀ᵐ X ∂iidLaw ν n, ∀ (s : P) (i : Fin n), cd ν (X i) ≠ cd ν s := by
    refine ae_all_iff.mpr fun s => ae_all_iff.mpr fun i => ?_
    refine (Measure.quasiMeasurePreserving_eval (fun _ : Fin n => ν) i).ae
      (p := fun y => cd ν y ≠ cd ν s) ?_
    have : ∀ᵐ u ∂uniformTime, u ≠ cd ν s := by
      rw [ae_iff]; simp
    exact (cd_law ν).quasiMeasurePreserving.ae this
  have e1 : iidLaw ν n {X | ecd ν P X ∈ E} ≤ iidLaw uniformTime n (q ⁻¹' E) := by
    rw [← hF.measure_preimage (hq hE).nullMeasurableSet]
    refine measure_mono_ae ?_
    filter_upwards [hne] with X hX hXE
    have : q (fun i => cd ν (X i)) = ecd ν P X := by
      ext s
      simp only [q, ecd]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h1 : X i ≤ s
      · rw [ite_eq_left h1, ite_eq_left (lt_of_le_of_ne (cd_mono ν h1) (hX s i))]
      · rw [ite_eq_right h1, ite_eq_right (not_lt.mpr (cd_mono ν (not_le.mp h1).le))]
    change q (fun i => cd ν (X i)) ∈ E
    rw [this]; exact hXE
  have hHm : Measurable fun ω (s : P) => √n * B (cd ν s) ω :=
    Measurable.of_eval fun k => (hB.measurable _).const_mul _
  refine e1.trans ?_
  rw [← hU.measure_preimage (hq hE).nullMeasurableSet, ← Measure.map_apply (measurable_gcd ν P n) hS,
    ← gcd_law ν P n hB, Measure.map_apply hHm hS]
  have hbad : μ {ω | C * log n + x < D ω} ≤ ENNReal.ofReal (C * exp (-c * x)) := by
    rw [← ofReal_measureReal]; exact ENNReal.ofReal_le_ofReal (ht x hx)
  refine le_trans (measure_mono_ae ?_) ((measure_union_le _ _).trans (add_le_add_left hbad _))
  filter_upwards [hdiff] with ω h1 hω
  by_cases hd : C * log n + x < D ω
  · exact .inl hd
  refine .inr (hES _ hω _ fun s => ?_)
  have e2 := h1 _ (cd_mem ν s)
  have e3 : q (U ω) s = n * (leftCDF (U ω) (cd ν s) - cd ν s) := by
    simp only [q, leftCDF]; rw [mul_sub, mul_div_cancel₀ _ hn'.ne']
  rw [e3]
  exact e2.trans (not_lt.mp hd)

end OracleCount.RegularSecond.LineFormula
