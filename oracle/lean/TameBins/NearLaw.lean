module

public import TameBins.NearBasic
import Mathlib.Tactic

/-!
# The observations in one interval, for every density

The lemmas `Piece.sub_law`, `Piece.sub_integral` and `Piece.sub_ae` of `LineUpper.Subsample` without
the condition that the density is square integrable. Given their number, the observations in an
interval are independent with the conditional density.
-/

open MeasureTheory Set Filter
open scoped Classical ENNReal
noncomputable section
@[expose] public section
namespace TameBins
open OracleCount
variable {f φ γ : ℝ → ℝ} {n : ℕ} {X : Fin n → ℝ} {u w q : ℝ}

/-- Given the indices of the observations in the interval, these observations are iid with the
conditional density. -/
theorem sub_law (hP : OracleCount.Piece f u w q φ γ) (hf : Density f) (A : Finset (Fin n)) :
    ((OracleCount.sampleLaw n (tailLaw f)).restrict (slice (Ico u (u+w)) A)).map (sub u w A) =
      (OracleCount.sampleLaw n (tailLaw f) (slice (Ico u (u+w)) A)) • iidLaw (densLaw φ) A.card := by
  have := hf.tail
  have := hP.dens.prob
  set μ := OracleCount.sampleLaw n (tailLaw f)
  set S := Ico u (u+w)
  set e := A.orderEmbOfFin rfl
  have val (t : Fin A.card → Set ℝ) (ht : ∀ j, MeasurableSet (t j)) :
      μ (sub u w A ⁻¹' univ.pi t ∩ slice S A) =
        (∏ j, ENNReal.ofReal q * densLaw φ (t j)) * ∏ _i ∈ Aᶜ, tailLaw f Sᶜ := by
    have h1 : sub u w A ⁻¹' univ.pi t ∩ slice S A =
        univ.pi fun i => {x | x ∈ (if i ∈ A then S else Sᶜ) ∧ ∀ j, e j = i → (x-u)/w ∈ t j} := by
      ext X
      rw [slice_eq]
      simp only [mem_inter_iff, mem_preimage, mem_univ_pi, mem_ofPred_eq]
      constructor
      · rintro ⟨h1, h2⟩ i
        exact ⟨h2 i, fun j hj => hj ▸ h1 j⟩
      · intro h
        exact ⟨fun j => (h (e j)).2 j rfl, fun i => (h i).1⟩
    have hre (H : Fin n → ℝ≥0∞) : ∏ i ∈ A, H i = ∏ j, H (e j) := by
      conv_lhs => rw [← Finset.map_orderEmbOfFin_univ A rfl]
      rw [Finset.prod_map]; rfl
    rw [h1, Measure.pi_pi, ← Finset.prod_mul_prod_compl A, hre]
    congr 1
    · refine Finset.prod_congr rfl fun j _ => ?_
      rw [← hP.law (ht j)]
      congr 1
      ext x
      have h3 : e j ∈ A := A.orderEmbOfFin_mem rfl j
      simp only [h3, ite_true, mem_ofPred_eq, mem_inter_iff, mem_preimage]
      refine and_congr_right fun _ => ⟨fun h => h j rfl, fun h k hk => ?_⟩
      rw [e.injective hk]; exact h
    · refine Finset.prod_congr rfl fun i hi => ?_
      have hi' := Finset.mem_compl.mp hi
      congr 1
      ext x
      simp only [hi', ite_false, mem_ofPred_eq, and_iff_left_iff_imp]
      rintro - j rfl
      exact (hi' (A.orderEmbOfFin_mem rfl j)).elim
  set c := μ (slice S A)
  have hc : c = (∏ _j : Fin A.card, ENNReal.ofReal q) * ∏ _i ∈ Aᶜ, tailLaw f Sᶜ := by
    have := val (fun _ => univ) fun _ => MeasurableSet.univ
    simpa [measure_univ] using this
  have hmap (t : Fin A.card → Set ℝ) (ht : ∀ j, MeasurableSet (t j)) :
      ((μ.restrict (slice S A)).map (sub u w A)) (univ.pi t) = c * ∏ j, densLaw φ (t j) := by
    have hpt : MeasurableSet (univ.pi t) := MeasurableSet.univ_pi ht
    rw [Measure.map_apply (sub_meas u w A) hpt, Measure.restrict_apply (sub_meas u w A hpt), val t ht,
      hc, Finset.prod_mul_distrib]
    ring
  by_cases h0 : c = 0
  · rw [h0, zero_smul, Measure.restrict_eq_zero.mpr h0, Measure.map_zero]
  · have hct : c ≠ ⊤ := measure_ne_top _ _
    have h1 : iidLaw (densLaw φ) A.card = c⁻¹ • (μ.restrict (slice S A)).map (sub u w A) := by
      refine Measure.pi_eq fun t ht => ?_
      rw [smul_apply, hmap t ht, smul_eq_mul, ← mul_assoc, ENNReal.inv_mul_cancel h0 hct, one_mul]
    rw [h1, smul_smul, ENNReal.mul_inv_cancel h0 hct, one_smul]

/-- Expectations over the observations in the interval. -/
theorem sub_integral (hP : OracleCount.Piece f u w q φ γ) (hf : Density f)
    {V : ∀ k, (Fin k → ℝ) → ℝ} {b : ℕ → ℝ} (hV : ∀ k, Integrable (V k) (iidLaw (densLaw φ) k))
    (hb : ∀ k, (∫ y, V k y ∂iidLaw (densLaw φ) k) ≤ b k) :
    Integrable (fun X : Fin n → ℝ => V _ (sub u w (inside X (Ico u (u+w))) X))
        (OracleCount.sampleLaw n (tailLaw f)) ∧
      (∫ X : Fin n → ℝ, V _ (sub u w (inside X (Ico u (u+w))) X) ∂OracleCount.sampleLaw n (tailLaw f)) ≤
        ∫ X, b (tally X (Ico u (u+w))) ∂OracleCount.sampleLaw n (tailLaw f) := by
  have := hf.tail
  have := hP.dens.prob
  set μ := OracleCount.sampleLaw n (tailLaw f)
  set S := Ico u (u+w)
  let F (A : Finset (Fin n)) (X : Fin n → ℝ) := V _ (sub u w A X)
  have h1 (X : Fin n → ℝ) : V _ (sub u w (inside X S) X) = ∑ A, (slice S A).indicator (F A) X :=
    slice_sum S F X
  have h2 (X : Fin n → ℝ) : b (tally X S) = ∑ A, (slice S A).indicator (fun _ => b A.card) X :=
    slice_sum S (fun A _ => b A.card) X
  have hS (A) : MeasurableSet (slice (n := n) S A) := slice_meas measurableSet_Ico A
  have hm (A : Finset (Fin n)) : Integrable (V A.card) ((μ.restrict (slice S A)).map (sub u w A)) := by
    rw [sub_law hP hf A]
    exact (hV _).smul_measure (measure_ne_top _ _)
  have hi (A) : IntegrableOn (F A) (slice S A) μ := (hm A).comp_measurable (sub_meas u w A)
  have hv (A) : (∫ X in slice S A, F A X ∂μ) = μ.real (slice S A) * ∫ y, V A.card y ∂iidLaw (densLaw φ) A.card := by
    have h3 := integral_map (sub_meas u w A).aemeasurable (hm A).aestronglyMeasurable
    rw [sub_law hP hf A, integral_smul_measure] at h3
    exact h3.symm
  simp_rw [h1, h2]
  refine ⟨integrable_finsetSum _ fun A _ => (integrable_indicator_iff (hS A)).mpr (hi A), ?_⟩
  rw [integral_finsetSum _ fun A _ => (integrable_indicator_iff (hS A)).mpr (hi A),
    integral_finsetSum _ fun A _ => (integrable_const (b A.card)).indicator (hS A)]
  refine Finset.sum_le_sum fun A _ => ?_
  rw [integral_indicator (hS A), hv, integral_indicator (hS A), setIntegral_const, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (hb _) measureReal_nonneg

/-- Almost sure properties of the observations in the interval. -/
theorem sub_ae (hP : OracleCount.Piece f u w q φ γ) (hf : Density f)
    {p : ∀ k, (Fin k → ℝ) → Prop} (h : ∀ k, ∀ᵐ y ∂iidLaw (densLaw φ) k, p k y) :
    ∀ᵐ X ∂OracleCount.sampleLaw n (tailLaw f), p _ (sub u w (inside X (Ico u (u+w))) X) := by
  have key : ∀ A : Finset (Fin n), ∀ᵐ X ∂OracleCount.sampleLaw n (tailLaw f),
      X ∈ slice (Ico u (u+w)) A → p _ (sub u w A X) := by
    intro A
    refine (ae_restrict_iff' (slice_meas measurableSet_Ico A)).mp ?_
    refine ae_of_ae_map (sub_meas u w A).aemeasurable ?_
    rw [sub_law hP hf A]
    exact Measure.ae_smul_measure (h _) _
  filter_upwards [ae_all_iff.mpr key] with X hX using hX _ rfl

end TameBins
