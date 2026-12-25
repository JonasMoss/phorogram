module

public import TameBins.NearLaw
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic

/-!
# The data in an interval and the data outside

Given their number, the observations in an interval are independent of the data outside, and iid. The
form used here: in the mean of a product `F · G`, where `F` does not depend on the places of the
observations in the interval and `G` is a statistic of these observations, one may replace `G` by its
mean for their number (`split_mean`).
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
@[expose] public section
namespace TameBins.FlatPiece
open OracleCount
variable {n : ℕ} {μ κ : Measure ℝ} {S : Set ℝ} {u w : ℝ}

/-- The statistic does not change if the observations in `S` are moved within `S`. -/
def Outside (S : Set ℝ) (F : (Fin n → ℝ) → ℂ) : Prop := ∀ X Y : Fin n → ℝ,
  inside X S = inside Y S → (∀ i ∉ inside X S, X i = Y i) → F X = F Y

theorem Outside.mul {F G : (Fin n → ℝ) → ℂ} (hF : Outside S F) (hG : Outside S G) :
    Outside S fun X => F X * G X := fun X Y h h' => by simp only [hF X Y h h', hG X Y h h']

theorem Outside.prod {ι : Type*} {s : Finset ι} {F : ι → (Fin n → ℝ) → ℂ}
    (h : ∀ i ∈ s, Outside S (F i)) : Outside S fun X => ∏ i ∈ s, F i X := fun X Y h1 h2 =>
  Finset.prod_congr rfl fun i hi => h i hi X Y h1 h2

/-- A sample from a law, seen in the interval `S`, is an iid sample from `κ`. -/
def Restricts (n : ℕ) (μ κ : Measure ℝ) (S : Set ℝ) (u w : ℝ) : Prop := ∀ A : Finset (Fin n),
  ((sampleLaw n μ).restrict (slice S A)).map (sub u w A) =
    (sampleLaw n μ (slice S A)) • iidLaw κ A.card

/-- Coordinates in `A` and outside of `A` are independent. -/
theorem slice_mul [IsProbabilityMeasure μ] (A : Finset (Fin n)) (hS : MeasurableSet S)
    {G : (A → ℝ) → ℂ} (hG : Measurable G)
    {F : ((Aᶜ : Finset (Fin n)) → ℝ) → ℂ} (hF : Measurable F) :
    ∫ X in slice S A, F (fun i => X i) * G (fun i => X i) ∂sampleLaw n μ =
      (∫ X, (univ.pi fun _ => Sᶜ).indicator F (fun i : (Aᶜ : Finset (Fin n)) => X i)
          ∂sampleLaw n μ) *
        ∫ X, (univ.pi fun _ => S).indicator G (fun i : A => X i) ∂sampleLaw n μ := by
  have hi : iIndepFun (fun (i : Fin n) (X : Fin n → ℝ) => X i) (sampleLaw n μ) :=
    iIndepFun_pi (X := fun _ x => x) fun _ => aemeasurable_id
  have h1 := hi.indepFun_finset Aᶜ A disjoint_compl_left fun i => measurable_pi_apply i
  have m1 : Measurable ((univ.pi fun _ => Sᶜ).indicator F) :=
    hF.indicator (MeasurableSet.univ_pi fun _ => hS.compl)
  have m2 : Measurable ((univ.pi fun _ => S).indicator G) :=
    hG.indicator (MeasurableSet.univ_pi fun _ => hS)
  have h2 := h1.comp m1 m2
  have h3 := h2.integral_fun_mul_eq_mul_integral
    (m1.comp (Measurable.of_eval fun i => measurable_pi_apply _)).aestronglyMeasurable
    (m2.comp (Measurable.of_eval fun i => measurable_pi_apply _)).aestronglyMeasurable
  refine Eq.trans ?_ h3
  rw [← integral_indicator (slice_meas hS A)]
  refine integral_congr_ae (ae_of_all _ fun X => ?_)
  have e : X ∈ slice S A ↔ (fun i : (Aᶜ : Finset (Fin n)) => X i) ∈ (univ.pi fun _ => Sᶜ) ∧
      (fun i : A => X i) ∈ (univ.pi fun _ => S) := by
    rw [slice_eq]
    simp only [mem_univ_pi, Subtype.forall, Finset.mem_compl]
    constructor
    · intro h
      exact ⟨fun i hi => by simpa [hi] using h i, fun i hi => by simpa [hi] using h i⟩
    · rintro ⟨h1, h2⟩ i
      by_cases hi : i ∈ A
      · simpa [hi] using h2 i hi
      · simpa [hi] using h1 i hi
  by_cases h4 : (fun i : (Aᶜ : Finset (Fin n)) => X i) ∈ (univ.pi fun _ => Sᶜ) <;>
  by_cases h5 : (fun i : A => X i) ∈ (univ.pi fun _ => S) <;>
  simp [indicator, e, h4, h5, Function.comp]

/-- **One may average over the places of the observations in the interval.** -/
theorem split_mean [IsProbabilityMeasure μ] [IsProbabilityMeasure κ] (hS : MeasurableSet S)
    (hne : S.Nonempty) (hR : Restricts n μ κ S u w) {F : (Fin n → ℝ) → ℂ} (hF : Measurable F)
    (hFo : Outside S F) {B : ℝ} (hFb : ∀ X, ‖F X‖ ≤ B) {G : ∀ k : ℕ, (Fin k → ℝ) → ℂ}
    (hG : ∀ k, Measurable (G k)) {B' : ℝ} (hGb : ∀ k, k ≤ n → ∀ y, ‖G k y‖ ≤ B') :
    ∫ X, F X * G (inside X S).card (sub u w (inside X S) X) ∂sampleLaw n μ =
      ∫ X, F X * (∫ y, G (inside X S).card y ∂iidLaw κ (inside X S).card) ∂sampleLaw n μ := by
  obtain ⟨x₀, hx₀⟩ := hne
  have hB : 0 ≤ B := (norm_nonneg _).trans (hFb 0)
  have hcard (A : Finset (Fin n)) : A.card ≤ n := by simpa using A.card_le_univ
  have hB' : 0 ≤ B' := (norm_nonneg _).trans (hGb 0 (Nat.zero_le n) 0)
  let c (A : Finset (Fin n)) : ℂ := ∫ y, G A.card y ∂iidLaw κ A.card
  have hc (A : Finset (Fin n)) : ‖c A‖ ≤ B' := by
    refine (norm_integral_le_of_norm_le_const (ae_of_all _ (hGb _ (hcard A)))).trans ?_
    simp
  have i1 (A : Finset (Fin n)) :
      Integrable (fun X => F X * G A.card (sub u w A X)) (sampleLaw n μ) :=
    .of_bound (hF.mul ((hG _).comp (sub_meas u w A))).aestronglyMeasurable (B*B')
      (ae_of_all _ fun X => by
        rw [norm_mul]; exact mul_le_mul (hFb X) (hGb _ (hcard A) _) (norm_nonneg _) hB)
  have i2 (A : Finset (Fin n)) : Integrable (fun X => F X * c A) (sampleLaw n μ) :=
    .of_bound (hF.mul_const _).aestronglyMeasurable (B*B') (ae_of_all _ fun X => by
        rw [norm_mul]; exact mul_le_mul (hFb X) (hc A) (norm_nonneg _) hB)
  have dec (H : Finset (Fin n) → (Fin n → ℝ) → ℂ) (hH : ∀ A, Integrable (H A) (sampleLaw n μ)) :
      ∫ X, H (inside X S) X ∂sampleLaw n μ = ∑ A, ∫ X in slice S A, H A X ∂sampleLaw n μ := by
    simp only [← integral_indicator (slice_meas hS _)]
    rw [← integral_finsetSum _ fun A _ => (hH A).indicator (slice_meas hS A)]
    exact integral_congr_ae (ae_of_all _ fun X => by
      simp only [indicator]
      rw [Finset.sum_eq_single (inside X S)]
      · exact (ite_eq_left (show X ∈ slice S (inside X S) from rfl)).symm
      · intro A _ hA; exact ite_eq_right fun h : inside X S = A => hA h.symm
      · simp)
  rw [dec (fun A X => F X * G A.card (sub u w A X)) i1, dec (fun A X => F X * c A) i2]
  refine Finset.sum_congr rfl fun A _ => ?_
  -- the two factors as functions of the coordinates outside of A and in A
  let F' (y : (Aᶜ : Finset (Fin n)) → ℝ) : ℂ :=
    F fun i => if h : i ∈ A then x₀ else y ⟨i, Finset.mem_compl.mpr h⟩
  let G' (y : A → ℝ) : ℂ :=
    G A.card fun j => (y ⟨A.orderEmbOfFin rfl j, A.orderEmbOfFin_mem rfl j⟩ - u)/w
  have hF' : Measurable F' := hF.comp (Measurable.of_eval fun i => by
    by_cases h : i ∈ A
    · simp only [h, dite_true]; exact measurable_const
    · simp only [h, dite_false]; exact measurable_pi_apply _)
  have hG' : Measurable G' := by
    refine (hG _).comp (Measurable.of_eval fun j => ?_)
    have h : Measurable fun y : A → ℝ => y ⟨A.orderEmbOfFin rfl j, A.orderEmbOfFin_mem rfl j⟩ :=
      measurable_pi_apply _
    exact (h.sub_const u).div_const w
  have eF {X : Fin n → ℝ} (hX : X ∈ slice S A) : F X = F' fun i => X i := by
    have hX : inside X S = A := hX
    have h1 (i : Fin n) : X i ∈ S ↔ i ∈ A := by rw [← hX, mem_inside]
    refine hFo _ _ ?_ fun i hi => ?_
    · ext i
      simp only [mem_inside]
      by_cases h : i ∈ A
      · simp [h, h1, hx₀]
      · simp [h]
    · rw [hX] at hi; simp [hi]
  have e1 : ∫ X in slice S A, F X * G A.card (sub u w A X) ∂sampleLaw n μ =
      ∫ X in slice S A, F' (fun i => X i) * G' (fun i => X i) ∂sampleLaw n μ :=
    setIntegral_congr_fun (slice_meas hS A) fun X hX => by
      simp only [eF hX]; rfl
  have e2 : ∫ X in slice S A, F X * c A ∂sampleLaw n μ =
      ∫ X in slice S A, F' (fun i => X i) * (fun _ : A → ℝ => c A) (fun i => X i)
        ∂sampleLaw n μ :=
    setIntegral_congr_fun (slice_meas hS A) fun X hX => by simp only [eF hX]
  have e3 : ∫ X in slice S A, G' (fun i => X i) ∂sampleLaw n μ =
      ((sampleLaw n μ).real (slice S A)) • c A := by
    have h1 : ∫ X in slice S A, G' (fun i => X i) ∂sampleLaw n μ =
        ∫ y, G A.card y ∂((sampleLaw n μ).restrict (slice S A)).map (sub u w A) :=
      (integral_map (sub_meas u w A).aemeasurable (hG _).aestronglyMeasurable).symm
    rw [h1, hR A, integral_smul_measure]; rfl
  have g1 := slice_mul (μ := μ) A hS hG' (F := fun _ => 1) measurable_const
  have g2 := slice_mul (μ := μ) A hS (G := fun _ => c A) measurable_const (F := fun _ => 1)
    measurable_const
  rw [e1, e2, slice_mul A hS hG' hF', slice_mul A hS measurable_const hF']
  simp only [one_mul] at g1 g2
  rw [e3] at g1
  rw [setIntegral_const] at g2
  by_cases h0 : ∫ X, (univ.pi fun _ => Sᶜ).indicator (fun _ => (1:ℂ))
      (fun i : (Aᶜ : Finset (Fin n)) => X i) ∂sampleLaw n μ = 0
  · -- no room outside
    have h1 : ∫ X, (univ.pi fun _ => Sᶜ).indicator F'
        (fun i : (Aᶜ : Finset (Fin n)) => X i) ∂sampleLaw n μ = 0 := by
      let T : Set (Fin n → ℝ) := {X | (fun i : (Aᶜ : Finset (Fin n)) => X i) ∈ univ.pi fun _ => Sᶜ}
      have hT : MeasurableSet T := (MeasurableSet.univ_pi fun _ => hS.compl).preimage
        (Measurable.of_eval fun i => measurable_pi_apply _)
      have h2 : ∫ X, T.indicator (fun _ => (1:ℂ)) X ∂sampleLaw n μ = 0 := h0
      rw [integral_indicator hT, setIntegral_const, Complex.real_smul, mul_one,
        Complex.ofReal_eq_zero, measureReal_eq_zero_iff] at h2
      change ∫ X, T.indicator (fun X => F' fun i => X i) X ∂sampleLaw n μ = 0
      rw [integral_indicator hT, Measure.restrict_eq_zero.mpr h2, integral_zero_measure]
    rw [h1, zero_mul, zero_mul]
  · congr 1
    exact mul_left_cancel₀ h0 (g1.symm.trans g2)

end TameBins.FlatPiece
