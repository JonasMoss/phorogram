module

public import TameBins.FlatSplit
import Mathlib.Tactic

/-!
# A sample, seen in one set

`restricts_of`: given which observations of a sample are in `S`, these are iid from the conditional
law. `split_real` is `split_mean` for real statistics. `mark_law`: the mean of a function of the
number of observations in `S` times a product over the others. `card_law`: this number is binomial.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
@[expose] public section
namespace TwoNormal
open OracleCount (iidLaw inside sub slice slice_meas sub_meas slice_eq mem_inside)
open TameBins.FlatPiece (Restricts Outside split_mean)

variable {n : ℕ} {μ κ : Measure ℝ} {S : Set ℝ} {u w : ℝ}

/-- **The observations in a set are iid** from the conditional law. -/
theorem restricts_of [IsProbabilityMeasure μ] [IsProbabilityMeasure κ]
    (h : ∀ t, MeasurableSet t → μ (S ∩ (fun x => (x - u) / w) ⁻¹' t) = μ S * κ t) (n : ℕ) :
    Restricts n μ κ S u w := by
  intro A
  set P := OracleCount.sampleLaw n μ
  set e := A.orderEmbOfFin rfl
  have val (t : Fin A.card → Set ℝ) (ht : ∀ j, MeasurableSet (t j)) :
      P (sub u w A ⁻¹' univ.pi t ∩ slice S A) =
        (∏ j, μ S * κ (t j)) * ∏ _i ∈ Aᶜ, μ Sᶜ := by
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
      rw [← h _ (ht j)]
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
  set c := P (slice S A)
  have hc : c = (∏ _j : Fin A.card, μ S) * ∏ _i ∈ Aᶜ, μ Sᶜ := by
    have := val (fun _ => univ) fun _ => MeasurableSet.univ
    simpa [measure_univ] using this
  have hmap (t : Fin A.card → Set ℝ) (ht : ∀ j, MeasurableSet (t j)) :
      ((P.restrict (slice S A)).map (sub u w A)) (univ.pi t) = c * ∏ j, κ (t j) := by
    have hpt : MeasurableSet (univ.pi t) := MeasurableSet.univ_pi ht
    rw [Measure.map_apply (sub_meas u w A) hpt, Measure.restrict_apply (sub_meas u w A hpt),
      val t ht, hc, Finset.prod_mul_distrib]
    ring
  by_cases h0 : c = 0
  · rw [h0, zero_smul, Measure.restrict_eq_zero.mpr h0, Measure.map_zero]
  · have hct : c ≠ ⊤ := measure_ne_top _ _
    have h1 : iidLaw κ A.card = c⁻¹ • (P.restrict (slice S A)).map (sub u w A) := by
      refine Measure.pi_eq fun t ht => ?_
      rw [smul_apply, hmap t ht, smul_eq_mul, ← mul_assoc, ENNReal.inv_mul_cancel h0 hct, one_mul]
    rw [h1, smul_smul, ENNReal.mul_inv_cancel h0 hct, one_smul]

/-- `split_mean` for real statistics. -/
theorem split_real [IsProbabilityMeasure μ] [IsProbabilityMeasure κ] (hS : MeasurableSet S)
    (hne : S.Nonempty) (hR : Restricts n μ κ S u w) {F : (Fin n → ℝ) → ℝ} (hF : Measurable F)
    (hFo : ∀ X Y : Fin n → ℝ, inside X S = inside Y S → (∀ i ∉ inside X S, X i = Y i) → F X = F Y)
    {B : ℝ} (hFb : ∀ X, |F X| ≤ B) {G : ∀ k : ℕ, (Fin k → ℝ) → ℝ} (hG : ∀ k, Measurable (G k))
    {B' : ℝ} (hGb : ∀ k, k ≤ n → ∀ y, |G k y| ≤ B') :
    ∫ X, F X * G (inside X S).card (sub u w (inside X S) X) ∂iidLaw μ n =
      ∫ X, F X * (∫ y, G (inside X S).card y ∂iidLaw κ (inside X S).card) ∂iidLaw μ n := by
  have h := split_mean hS hne hR (F := fun X => (F X : ℂ)) (Complex.measurable_ofReal.comp hF)
    (fun X Y h h' => by simp only [hFo X Y h h']) (B := B)
    (fun X => by rw [Complex.norm_real]; exact hFb X)
    (G := fun k y => (G k y : ℂ)) (fun k => Complex.measurable_ofReal.comp (hG k)) (B' := B')
    (fun k hk y => by rw [Complex.norm_real]; exact hGb k hk y)
  simp only [← Complex.ofReal_mul] at h
  exact_mod_cast h

/-- **The number of observations in `S`, and a product over the others.** -/
theorem mark_law [IsProbabilityMeasure μ] (hS : MeasurableSet S) {a : ℝ → ℂ} (ha : Measurable a)
    {b : ℝ} (hb : ∀ x, ‖a x‖ ≤ b) (Φ : ℕ → ℂ) (n : ℕ) :
    ∫ X, Φ (inside X S).card * ∏ i, (open Classical in if X i ∈ S then 1 else a (X i))
      ∂iidLaw μ n = ∑ j ∈ Finset.range (n + 1), (n.choose j : ℂ) *
        (Φ j * ((μ.real S : ℂ) ^ j * (∫ x in Sᶜ, a x ∂μ) ^ (n - j))) := by
  classical
  let g (A : Finset (Fin n)) (i : Fin n) (x : ℝ) : ℂ :=
    if i ∈ A then S.indicator (fun _ => 1) x else Sᶜ.indicator a x
  have hg (A i) : Integrable (g A i) μ := by
    by_cases h : i ∈ A
    · simp only [g, h, ite_true]; exact (integrable_const 1).indicator hS
    · simp only [g, h, ite_false]
      exact (Integrable.of_bound ha.aestronglyMeasurable b (.of_forall hb)).indicator hS.compl
  have e (X : Fin n → ℝ) : Φ (inside X S).card * ∏ i, (if X i ∈ S then 1 else a (X i)) =
      ∑ A, Φ A.card * ∏ i, g A i (X i) := by
    rw [Finset.sum_eq_single (inside X S)]
    · congr 1
      refine Finset.prod_congr rfl fun i _ => ?_
      by_cases h : X i ∈ S <;> simp [g, h, mem_inside]
    · intro A _ hA
      obtain ⟨i, hi⟩ : ∃ i, ¬ (i ∈ A ↔ X i ∈ S) := by
        by_contra h
        push Not at h
        exact hA (Finset.ext fun i => by rw [mem_inside, h i])
      rw [Finset.prod_eq_zero (Finset.mem_univ i), mul_zero]
      by_cases h : i ∈ A <;> by_cases h' : X i ∈ S <;> simp [g, h, h'] at hi ⊢
    · simp
  have h1 (A : Finset (Fin n)) : ∫ X, ∏ i, g A i (X i) ∂iidLaw μ n =
      (μ.real S : ℂ) ^ A.card * (∫ x in Sᶜ, a x ∂μ) ^ (n - A.card) := by
    have := integral_fintype_prod_eq_prod (𝕜 := ℂ) (μ := fun _ : Fin n => μ) (g A)
    rw [iidLaw, this, ← Finset.prod_mul_prod_compl A,
      Finset.prod_congr rfl (g := fun _ => (μ.real S : ℂ)) fun i hi => ?_,
      Finset.prod_congr (s₁ := Aᶜ) rfl (g := fun _ => ∫ x in Sᶜ, a x ∂μ) fun i hi => ?_]
    · simp [Finset.card_compl]
    · simp only [g, Finset.mem_compl.1 hi, ite_false]; exact integral_indicator hS.compl
    · simp only [g, hi, ite_true]; rw [integral_indicator_const _ hS]; simp
  simp_rw [e]
  rw [integral_finsetSum _ fun A _ => ?_]
  · simp_rw [integral_const_mul, h1]
    have := Finset.sum_powerset_apply_card (α := ℂ) (x := (Finset.univ : Finset (Fin n)))
      fun j => Φ j * ((μ.real S : ℂ) ^ j * (∫ x in Sᶜ, a x ∂μ) ^ (n - j))
    simpa [nsmul_eq_mul] using this
  · exact (Integrable.fintype_prod (μ := fun _ : Fin n => μ) (hg A)).const_mul _

/-- **The number of observations in `S` is binomial.** -/
theorem card_law [IsProbabilityMeasure μ] (hS : MeasurableSet S) (φ : ℕ → ℝ) (n : ℕ) :
    ∫ X, φ (inside X S).card ∂iidLaw μ n = ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) *
      (μ.real S ^ j * (1 - μ.real S) ^ (n - j)) * φ j := by
  classical
  have h := mark_law (μ := μ) hS (a := fun _ => 1) measurable_const (b := 1) (by simp)
    (fun j => (φ j : ℂ)) n
  have h2 : ∫ _ in Sᶜ, (1 : ℂ) ∂μ = ((1 - μ.real S : ℝ) : ℂ) := by
    simp [measureReal_compl hS]
  simp only [ite_self, Finset.prod_const_one, mul_one, h2] at h
  have h3 : ((∫ X, φ (inside X S).card ∂iidLaw μ n : ℝ) : ℂ) = ((∑ j ∈ Finset.range (n + 1),
      (n.choose j : ℝ) * (μ.real S ^ j * (1 - μ.real S) ^ (n - j)) * φ j : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal, h]; push_cast
    exact Finset.sum_congr rfl fun j _ => by ring
  exact_mod_cast h3

end TwoNormal
