module

public import LineUpper.Piece
public import TailCounts.Chains
public import Mathlib.MeasureTheory.Function.Jacobian

/-! The observations in one interval. Given their number they are an iid sample of the
conditional density. The splitting is done over the finitely many sets of indices. -/

open MeasureTheory Set Filter
open scoped Classical ENNReal
noncomputable section
@[expose] public section
namespace OracleCount
variable {f φ γ : ℝ → ℝ} {n : ℕ} {X : Fin n → ℝ} {u w q : ℝ}

/-- The observations with indices in A, in the unit scale. -/
def sub (u w : ℝ) (A : Finset (Fin n)) (X : Fin n → ℝ) : Fin A.card → ℝ :=
  fun j => (X (A.orderEmbOfFin rfl j) - u)/w

theorem sub_subSample (X : Fin n → ℝ) (u : ℝ) (hw : 0 < w) :
    SubSample X (sub u w (inside X (Ico u (u+w))) X) u w := by
  intro l r hl hr
  set A := inside X (Ico u (u+w))
  rw [tally_Ico, tally_Ico, tally, tally]
  congr 1
  refine Finset.card_bij (fun j _ => A.orderEmbOfFin rfl j) (fun j hj => ?_)
    (fun i _ j _ h => (A.orderEmbOfFin rfl).injective h) fun i hi => ?_
  · have h1 := mem_inside.mp hj
    refine mem_inside.mpr ⟨?_, ?_⟩
    · have := h1.1; unfold sub at this; rw [le_div_iff₀ hw] at this; linarith
    · have := h1.2; unfold sub at this; rw [div_lt_iff₀ hw] at this; linarith
  · have h1 := mem_inside.mp hi
    have hiA : i ∈ A := by
      refine mem_inside.mpr ⟨?_, ?_⟩
      · have : 0 ≤ w*l := by positivity
        linarith [h1.1]
      · have : w*r ≤ w*1 := by gcongr
        linarith [h1.2]
    have h2 : i ∈ Set.range (A.orderEmbOfFin rfl) := by rw [Finset.range_orderEmbOfFin]; exact hiA
    obtain ⟨j, rfl⟩ := h2
    refine ⟨j, mem_inside.mpr ⟨?_, ?_⟩, rfl⟩
    · unfold sub; rw [le_div_iff₀ hw]; linarith [h1.1]
    · unfold sub; rw [div_lt_iff₀ hw]; linarith [h1.2]

/-- Law of one observation in the interval. -/
theorem Piece.law (hP : Piece f u w q φ γ) {t : Set ℝ} (ht : MeasurableSet t) :
    tailLaw f (Ico u (u+w) ∩ (fun x => (x-u)/w) ⁻¹' t) = ENNReal.ofReal q * densLaw φ t := by
  have hw := hP.hw
  have hm : Measurable fun x : ℝ => (x-u)/w := by fun_prop
  have h1 : Ico u (u+w) ∩ (fun x => (x-u)/w) ⁻¹' t = (fun x => u+w*x) '' (Ico 0 1 ∩ t) := by
    ext x
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨(x-u)/w, ⟨⟨div_nonneg (by linarith) hw.le, ?_⟩, h3⟩, by field_simp; ring⟩
      rw [div_lt_one hw]; linarith
    · rintro ⟨y, ⟨⟨h1, h2⟩, h3⟩, rfl⟩
      have h4 : (u+w*y-u)/w = y := by field_simp; ring
      refine ⟨⟨by dsimp only; have := mul_nonneg hw.le h1; linarith, ?_⟩, by
        rw [mem_preimage, h4]; exact h3⟩
      have : w*y < w*1 := by gcongr
      dsimp only; linarith
  have hs : MeasurableSet (Ico (0:ℝ) 1 ∩ t) := measurableSet_Ico.inter ht
  rw [tailLaw, withDensity_apply _ (measurableSet_Ico.inter (hm ht)), h1,
    lintegral_image_eq_lintegral_abs_deriv_mul hs (f' := fun _ => w)
      (fun x _ => by simpa using (((hasDerivAt_id x).const_mul w).const_add u).hasDerivWithinAt)
      (fun x _ y _ h => mul_left_cancel₀ hw.ne' (add_left_cancel h)),
    densLaw, withDensity_apply _ ht, Measure.restrict_restrict ht,
    ← lintegral_const_mul _ (hP.dens.cont.measurable.ennreal_ofReal)]
  have h2 : (t ∩ Ioc 0 1 : Set ℝ) =ᵐ[volume] (Ico 0 1 ∩ t : Set ℝ) := by
    rw [inter_comm]
    exact Filter.EventuallyEqSet.inter Ico_ae_eq_Ioc.symm (Filter.EventuallyEqSet.refl _ t)
  rw [Measure.restrict_congr_set h2]
  refine setLIntegral_congr_fun hs fun x hx => ?_
  rw [hP.eq x (Ico_subset_Icc_self hx.1), abs_of_pos hw, ← ENNReal.ofReal_mul hw.le,
    ← ENNReal.ofReal_mul hP.hq.le]
  congr 1
  field_simp

theorem Piece.law_zone (hP : Piece f u w q φ γ) : tailLaw f (Ico u (u+w)) = ENNReal.ofReal q := by
  have := hP.dens.prob
  have h := hP.law MeasurableSet.univ
  rwa [preimage_univ, inter_univ, measure_univ, mul_one] at h

/-- Samples whose observations in S are those with index in A. -/
def slice (S : Set ℝ) (A : Finset (Fin n)) : Set (Fin n → ℝ) := {X | inside X S = A}

theorem slice_eq (S : Set ℝ) (A : Finset (Fin n)) :
    slice S A = univ.pi fun i => if i ∈ A then S else Sᶜ := by
  ext X
  simp only [slice, mem_ofPred_eq, Finset.ext_iff, mem_inside, mem_univ_pi]
  refine forall_congr' fun i => ?_
  by_cases h : i ∈ A <;> simp [h]

theorem slice_meas {S : Set ℝ} (hS : MeasurableSet S) (A : Finset (Fin n)) :
    MeasurableSet (slice S A) := by
  rw [slice_eq]
  refine MeasurableSet.univ_pi fun i => ?_
  split_ifs
  exacts [hS, hS.compl]

theorem sub_meas (u w : ℝ) (A : Finset (Fin n)) : Measurable (sub u w A) :=
  Measurable.of_eval fun j => by
    have h : Measurable fun X : Fin n → ℝ => X (A.orderEmbOfFin rfl j) := measurable_pi_apply _
    exact (h.sub_const u).div_const w

/-- Given the indices of the observations in the interval, these observations are iid with the
conditional density. -/
theorem Piece.sub_law (hP : Piece f u w q φ γ) (hf : SquareDensity f) (A : Finset (Fin n)) :
    ((sampleLaw n (tailLaw f)).restrict (slice (Ico u (u+w)) A)).map (sub u w A) =
      (sampleLaw n (tailLaw f) (slice (Ico u (u+w)) A)) • iidLaw (densLaw φ) A.card := by
  have := hf.prob
  have := hP.dens.prob
  set μ := sampleLaw n (tailLaw f)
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

theorem slice_sum (S : Set ℝ) (F : Finset (Fin n) → (Fin n → ℝ) → ℝ) (X : Fin n → ℝ) :
    F (inside X S) X = ∑ A, (slice S A).indicator (F A) X := by
  rw [Finset.sum_eq_single (inside X S)]
  · exact (indicator_of_mem (show X ∈ slice S _ from rfl) _).symm
  · intro A _ hA
    exact indicator_of_notMem (fun h : inside X S = A => hA h.symm) _
  · simp

/-- Expectations over the observations in the interval. -/
theorem Piece.sub_integral (hP : Piece f u w q φ γ) (hf : SquareDensity f)
    {V : ∀ k, (Fin k → ℝ) → ℝ} {b : ℕ → ℝ} (hV : ∀ k, Integrable (V k) (iidLaw (densLaw φ) k))
    (hb : ∀ k, (∫ y, V k y ∂iidLaw (densLaw φ) k) ≤ b k) :
    Integrable (fun X : Fin n → ℝ => V _ (sub u w (inside X (Ico u (u+w))) X))
        (sampleLaw n (tailLaw f)) ∧
      (∫ X : Fin n → ℝ, V _ (sub u w (inside X (Ico u (u+w))) X) ∂sampleLaw n (tailLaw f)) ≤
        ∫ X, b (tally X (Ico u (u+w))) ∂sampleLaw n (tailLaw f) := by
  have := hf.prob
  have := hP.dens.prob
  set μ := sampleLaw n (tailLaw f)
  set S := Ico u (u+w)
  let F (A : Finset (Fin n)) (X : Fin n → ℝ) := V _ (sub u w A X)
  have h1 (X : Fin n → ℝ) : V _ (sub u w (inside X S) X) = ∑ A, (slice S A).indicator (F A) X :=
    slice_sum S F X
  have h2 (X : Fin n → ℝ) : b (tally X S) = ∑ A, (slice S A).indicator (fun _ => b A.card) X :=
    slice_sum S (fun A _ => b A.card) X
  have hS (A) : MeasurableSet (slice (n := n) S A) := slice_meas measurableSet_Ico A
  have hm (A : Finset (Fin n)) : Integrable (V A.card) ((μ.restrict (slice S A)).map (sub u w A)) := by
    rw [hP.sub_law hf A]
    exact (hV _).smul_measure (measure_ne_top _ _)
  have hi (A) : IntegrableOn (F A) (slice S A) μ := (hm A).comp_measurable (sub_meas u w A)
  have hv (A) : (∫ X in slice S A, F A X ∂μ) = μ.real (slice S A) * ∫ y, V A.card y ∂iidLaw (densLaw φ) A.card := by
    have h3 := integral_map (sub_meas u w A).aemeasurable (hm A).aestronglyMeasurable
    rw [hP.sub_law hf A, integral_smul_measure] at h3
    exact h3.symm
  simp_rw [h1, h2]
  refine ⟨integrable_finsetSum _ fun A _ => (integrable_indicator_iff (hS A)).mpr (hi A), ?_⟩
  rw [integral_finsetSum _ fun A _ => (integrable_indicator_iff (hS A)).mpr (hi A),
    integral_finsetSum _ fun A _ => (integrable_const (b A.card)).indicator (hS A)]
  refine Finset.sum_le_sum fun A _ => ?_
  rw [integral_indicator (hS A), hv, integral_indicator (hS A), setIntegral_const, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (hb _) measureReal_nonneg

/-- Almost sure properties of the observations in the interval. -/
theorem Piece.sub_ae (hP : Piece f u w q φ γ) (hf : SquareDensity f)
    {p : ∀ k, (Fin k → ℝ) → Prop} (h : ∀ k, ∀ᵐ y ∂iidLaw (densLaw φ) k, p k y) :
    ∀ᵐ X ∂sampleLaw n (tailLaw f), p _ (sub u w (inside X (Ico u (u+w))) X) := by
  have key : ∀ A : Finset (Fin n), ∀ᵐ X ∂sampleLaw n (tailLaw f),
      X ∈ slice (Ico u (u+w)) A → p _ (sub u w A X) := by
    intro A
    refine (ae_restrict_iff' (slice_meas measurableSet_Ico A)).mp ?_
    refine ae_of_ae_map (sub_meas u w A).aemeasurable ?_
    rw [hP.sub_law hf A]
    exact Measure.ae_smul_measure (h _) _
  filter_upwards [ae_all_iff.mpr key] with X hX using hX _ rfl

end OracleCount
