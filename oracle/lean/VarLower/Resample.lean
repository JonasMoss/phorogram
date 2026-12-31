module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-!
# Resampling the data in some sets

`refill W s x y` keeps `x` if it lies in none of the sets `W j`, `j ∈ s`, and is `y j` if it lies in
`W j`. If `x` has the law `P` and `y j` has the law `P` given `W j`, then the result has the law `P`
(`refill_law`). `square_le` bounds the square of a mean by a mean over the sample and a resampled one.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal ComplexConjugate
noncomputable section
@[expose] public section
namespace VarLower

/-! ### One mean -/

theorem mul_le_one' {a b : ℝ} (h1 : a ≤ 1) (h2 : 0 ≤ b) (h3 : b ≤ 1) : a * b ≤ 1 := by nlinarith

/-- **The square of a mean.** `R` resamples a part of the data, and a second resampling makes the
first one void. -/
theorem square_le {Ω Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Z] {P : Measure Ω}
    {ν : Measure Z} [IsProbabilityMeasure P] [IsProbabilityMeasure ν] {R : Ω × Z → Ω}
    (hR : MeasurePreserving R (P.prod ν) P)
    (hRR : ∀ x, ∀ᵐ z ∂ν, ∀ z', R (R (x, z), z') = R (x, z')) {h : Ω → ℂ}
    (hm : AEStronglyMeasurable h P) (hb : ∀ x, ‖h x‖ ≤ 1) :
    ‖∫ x, h x ∂P‖ ^ 2 ≤ ‖∫ p, h p.1 * conj (h (R p)) ∂P.prod ν‖ := by
  set g : Ω → ℂ := fun x => ∫ z, h (R (x, z)) ∂ν with hg
  have hRm : AEStronglyMeasurable (fun p => h (R p)) (P.prod ν) :=
    hm.comp_measurePreserving hR
  have iR : Integrable (fun p => h (R p)) (P.prod ν) :=
    Integrable.of_bound hRm 1 (.of_forall fun p => hb _)
  have gb (x) : ‖g x‖ ≤ 1 := (norm_integral_le_of_norm_le_const (.of_forall fun z => hb _)).trans
    (by simp)
  have gm : AEStronglyMeasurable g P := iR.aestronglyMeasurable.integral_prod_right'
  have ig : Integrable g P := Integrable.of_bound gm 1 (.of_forall gb)
  have e1 : ∫ x, h x ∂P = ∫ x, g x ∂P := by
    rw [hg, ← integral_prod _ iR]
    rw [← hR.map_eq] at hm
    rw [← integral_map hR.aemeasurable hm, hR.map_eq]
  have gR (x) : ∀ᵐ z ∂ν, g (R (x, z)) = g x := (hRR x).mono fun z hz => by
    simp only [hg, hz]
  set H : Ω → ℂ := fun x => h x * conj (g x) with hH
  have Hm : AEStronglyMeasurable H P := hm.mul (Complex.continuous_conj.comp_aestronglyMeasurable gm)
  have e2 : ∫ x, h x * conj (g x) ∂P = ∫ x, ((‖g x‖ ^ 2 : ℝ) : ℂ) ∂P := by
    have i1 : Integrable (fun p => H (R p)) (P.prod ν) := by
      refine Integrable.of_bound (Hm.comp_measurePreserving hR) 1 (.of_forall fun p => ?_)
      rw [hH]; simp only [norm_mul, RCLike.norm_conj]
      exact mul_le_one' (hb _) (norm_nonneg _) (gb _)
    have Hm' := Hm
    rw [← hR.map_eq] at Hm'
    calc ∫ x, h x * conj (g x) ∂P = ∫ p, H (R p) ∂P.prod ν := by
          rw [← integral_map hR.aemeasurable Hm', hR.map_eq]
      _ = ∫ x, ∫ z, H (R (x, z)) ∂ν ∂P := integral_prod _ i1
      _ = _ := by
          refine integral_congr_ae (.of_forall fun x => ?_)
          have : ∫ z, H (R (x, z)) ∂ν = ∫ z, h (R (x, z)) * conj (g x) ∂ν :=
            integral_congr_ae ((gR x).mono fun z hz => by simp only [hH, hz])
          simp only [this]
          rw [integral_mul_const]
          change g x * conj (g x) = _
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have e3 : ∫ p, h p.1 * conj (h (R p)) ∂P.prod ν = ∫ x, h x * conj (g x) ∂P := by
    rw [integral_prod]
    · refine integral_congr_ae (.of_forall fun x => ?_)
      simp only
      rw [integral_const_mul, integral_conj]
    · refine Integrable.of_bound ((hm.comp_fst).mul
        (Complex.continuous_conj.comp_aestronglyMeasurable hRm)) 1 (.of_forall fun p => ?_)
      simp only [norm_mul, RCLike.norm_conj]
      exact mul_le_one' (hb _) (norm_nonneg _) (hb _)
  rw [e3, e2, integral_complex_ofReal, Complex.norm_real, e1, Real.norm_of_nonneg
    (integral_nonneg fun x => by positivity)]
  have i2 : Integrable (fun x => ‖g x‖) P := ig.norm
  have i3 : Integrable (fun x => ‖g x‖ ^ 2) P :=
    Integrable.of_bound (gm.norm.pow 2) 1 (.of_forall fun x => by
      rw [Real.norm_of_nonneg (by positivity)]; exact pow_le_one₀ (norm_nonneg _) (gb x))
  have k1 : ‖∫ x, g x ∂P‖ ≤ ∫ x, ‖g x‖ ∂P := norm_integral_le_integral_norm _
  have k2 : (∫ x, ‖g x‖ ∂P) ^ 2 ≤ ∫ x, ‖g x‖ ^ 2 ∂P := by
    set c := ∫ x, ‖g x‖ ∂P with hc
    have k3 : 0 ≤ ∫ x, (‖g x‖ - c) ^ 2 ∂P := integral_nonneg fun x => sq_nonneg _
    have k4 : ∫ x, (‖g x‖ - c) ^ 2 ∂P = ∫ x, ‖g x‖ ^ 2 ∂P - 2 * c * c + c ^ 2 := by
      have : (fun x => (‖g x‖ - c) ^ 2) = fun x => ‖g x‖ ^ 2 - 2 * c * ‖g x‖ + c ^ 2 := by
        funext x; ring
      have i4 : Integrable (fun x => 2 * c * ‖g x‖) P := i2.const_mul _
      have i5 : Integrable (fun x => ‖g x‖ ^ 2 - 2 * c * ‖g x‖) P := i3.sub i4
      rw [this, integral_add i5 (integrable_const _), integral_sub i3 i4, integral_const_mul]
      simp [← hc]
    linarith [show 2 * c * c = 2 * c ^ 2 by ring]
  exact (pow_le_pow_left₀ (norm_nonneg _) k1 2).trans k2

/-! ### Samples -/

/-- A resampling of one observation gives a resampling of a sample. -/
theorem sample_preserving {E : Type*} [MeasurableSpace E] {P : Measure ℝ} {Q : Measure E}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {ρ : ℝ × E → ℝ}
    (hρ : MeasurePreserving ρ (P.prod Q) P) (n : ℕ) :
    MeasurePreserving (fun p : (Fin n → ℝ) × (Fin n → E) => fun i => ρ (p.1 i, p.2 i))
      ((Measure.pi fun _ => P).prod (Measure.pi fun _ => Q)) (Measure.pi fun _ => P) := by
  have h1 := (measurePreserving_arrowProdEquivProdArrow ℝ E (Fin n) (fun _ => P) fun _ => Q).symm
  have h2 := measurePreserving_pi (fun _ : Fin n => P.prod Q) (fun _ => P) (fun _ => hρ)
  exact h2.comp h1

/-! ### Refilling -/

variable {M : ℕ} {W : Fin M → Set ℝ} {s : Finset (Fin M)} {P : Measure ℝ}

open Classical in
/-- Replace `x` by `y j` if it lies in `W j` for some `j ∈ s`. -/
def refill (W : Fin M → Set ℝ) (s : Finset (Fin M)) (p : ℝ × (Fin M → ℝ)) : ℝ :=
  if ∃ j ∈ s, p.1 ∈ W j then ∑ j ∈ s, if p.1 ∈ W j then p.2 j else 0 else p.1

theorem refill_out {x : ℝ} {y : Fin M → ℝ} (h : ∀ j ∈ s, x ∉ W j) : refill W s (x, y) = x := by
  rw [refill, ite_eq_right]; push Not; exact h

theorem refill_in (hW : Pairwise fun i j => Disjoint (W i) (W j)) {x : ℝ} {y : Fin M → ℝ}
    {j : Fin M} (hj : j ∈ s) (h : x ∈ W j) : refill W s (x, y) = y j := by
  classical
  rw [refill, ite_eq_left ⟨j, hj, h⟩, Finset.sum_eq_single j, ite_eq_left h]
  · intro i _ hi
    exact ite_eq_right fun h' => disjoint_left.1 (hW hi) h' h
  · exact fun h => absurd hj h

theorem refill_meas (hm : ∀ j, MeasurableSet (W j)) : Measurable (refill W s) := by
  classical
  have h1 : MeasurableSet {p : ℝ × (Fin M → ℝ) | ∃ j ∈ s, p.1 ∈ W j} := by
    have : {p : ℝ × (Fin M → ℝ) | ∃ j ∈ s, p.1 ∈ W j} = ⋃ j ∈ s, Prod.fst ⁻¹' W j := by
      ext p; simp
    rw [this]
    exact .biUnion s.countable_toSet fun j _ => measurable_fst (hm j)
  refine Measurable.ite h1 (Finset.measurable_sum _ fun j _ => ?_) measurable_fst
  exact Measurable.ite (measurable_fst (hm j)) ((measurable_pi_apply j).comp measurable_snd)
    measurable_const

/-- The law of the new observations. -/
def fresh (P : Measure ℝ) (W : Fin M → Set ℝ) : Measure (Fin M → ℝ) :=
  Measure.pi fun j => ProbabilityTheory.cond P (W j)

/-- **The law is preserved.** -/
theorem refill_law [IsProbabilityMeasure P] (hm : ∀ j, MeasurableSet (W j))
    (hW : Pairwise fun i j => Disjoint (W i) (W j)) (h0 : ∀ j, P (W j) ≠ 0) :
    MeasurePreserving (refill W s) (P.prod (fresh P W)) P := by
  classical
  have hp (j) : IsProbabilityMeasure (ProbabilityTheory.cond P (W j)) :=
    cond_isProbabilityMeasure (h0 j)
  have hq : IsProbabilityMeasure (fresh P W) := by unfold fresh; infer_instance
  refine ⟨refill_meas hm, Measure.ext fun B hB => ?_⟩
  rw [Measure.map_apply (refill_meas hm) hB, Measure.prod_apply (refill_meas hm hB)]
  set V := ⋃ j ∈ s, W j with hV
  have hVm : MeasurableSet V := .biUnion s.countable_toSet fun j _ => hm j
  have key (x : ℝ) : fresh P W (Prod.mk x ⁻¹' (refill W s ⁻¹' B)) =
      Vᶜ.indicator (B.indicator 1) x +
        ∑ j ∈ s, (W j).indicator (fun _ => ProbabilityTheory.cond P (W j) B) x := by
    by_cases hx : x ∈ V
    · obtain ⟨j, hj, hxj⟩ : ∃ j ∈ s, x ∈ W j := by simpa [hV] using hx
      rw [indicator_of_notMem (by simpa using hx), zero_add, Finset.sum_eq_single j,
        indicator_of_mem hxj]
      · have : Prod.mk x ⁻¹' (refill W s ⁻¹' B) = (fun y : Fin M → ℝ => y j) ⁻¹' B := by
          ext y; simp only [mem_preimage, refill_in hW hj hxj]
        rw [this]
        exact (measurePreserving_eval _ j).measure_preimage hB.nullMeasurableSet
      · exact fun i _ hi => indicator_of_notMem (fun h' => disjoint_left.1 (hW hi) h' hxj) _
      · exact fun h => absurd hj h
    · have hx' : ∀ j ∈ s, x ∉ W j := by simpa [hV] using hx
      rw [indicator_of_mem (by simpa using hx), Finset.sum_eq_zero fun j hj =>
        indicator_of_notMem (hx' j hj) _, add_zero]
      by_cases hB' : x ∈ B
      · rw [indicator_of_mem hB', show Prod.mk x ⁻¹' (refill W s ⁻¹' B) = univ by
          ext y; simp [refill_out hx', hB']]; simp
      · rw [indicator_of_notMem hB', show Prod.mk x ⁻¹' (refill W s ⁻¹' B) = ∅ by
          ext y; simp [refill_out hx', hB']]; simp
  simp_rw [key]
  rw [lintegral_add_left ((measurable_one.indicator hB).indicator hVm.compl),
    lintegral_finsetSum _ fun j _ => measurable_const.indicator (hm j),
    lintegral_indicator hVm.compl, lintegral_indicator_one hB, Measure.restrict_apply hB]
  have e1 (j) : ∫⁻ x, (W j).indicator (fun _ => ProbabilityTheory.cond P (W j) B) x ∂P =
      P (B ∩ W j) := by
    rw [lintegral_indicator_const (hm j), cond_apply (hm j), mul_comm, ← mul_assoc,
      ENNReal.mul_inv_cancel (h0 j) (measure_ne_top _ _), one_mul, inter_comm]
  simp_rw [e1]
  rw [← measure_biUnion_finset (fun i _ j _ hij => ((hW hij).mono inter_subset_right
    inter_subset_right)) fun j _ => hB.inter (hm j), ← inter_iUnion₂, ← hV, add_comm]
  exact measure_inter_add_sdiff B hVm

end VarLower
