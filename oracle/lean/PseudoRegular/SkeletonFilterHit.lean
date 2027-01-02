module

public import PseudoRegular.SkeletonFilterCells
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Set TopologicalSpace
open scoped NNReal Topology Function
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

local notation "Path" => C(unitInterval, ℝ)
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {Y : Ω → Path}
variable {k : ℕ} {U : ChainRow k → Set ℝ} {b : ChainRow k → Bool} {j : ℕ}
  {l : ChainRow k → ℤ} {q : ChainRow k → ℚ}

variable [IsFiniteMeasure P]

/-- A positive lower bound on every observable part of a test implies
positive conditional probability almost everywhere on the test. -/
theorem conditional_test {m' : MeasurableSpace Ω} (hm : m' ≤ m)
    {E T : Set Ω} (he : MeasurableSet[m] E) (ht : MeasurableSet[m'] T)
    {p : ℝ} (hp : 0 < p)
    (hl : ∀ A : Set Ω, MeasurableSet[m'] A → A ⊆ T → p * P.real A ≤ P.real (A ∩ E)) :
    ∀ᵐ ω ∂P, ω ∈ T → p/2 < P[E.indicator (fun _ => (1:ℝ)) | m'] ω := by
  let f := E.indicator fun _ => (1:ℝ)
  let F := P[f | m']
  let A := T ∩ {ω | F ω ≤ p/2}
  have hF : Measurable[m'] F := stronglyMeasurable_condExp.measurable
  have ha : MeasurableSet[m'] A := ht.inter (measurableSet_le hF measurable_const)
  have hi : Integrable f P := (integrable_const _).indicator he
  have h1 : (∫ ω in A, F ω ∂P) ≤ ∫ _ in A, p/2 ∂P :=
    setIntegral_mono_on integrable_condExp.integrableOn (integrable_const _).integrableOn
      (hm _ ha) (fun _ h => h.2)
  have h2 : ∫ ω in A, F ω ∂P = P.real (A ∩ E) := by
    unfold F
    rw [setIntegral_condExp hm hi ha]
    unfold f
    rw [setIntegral_indicator he,setIntegral_const,smul_eq_mul,mul_one]
  rw [h2,setIntegral_const,smul_eq_mul] at h1
  have h3 := hl A ha inter_subset_left
  have h4 : P.real A = 0 := by
    apply le_antisymm _ measureReal_nonneg
    exact le_of_mul_le_mul_left (by linarith) hp
  have hz : P A = 0 := (measureReal_eq_zero_iff (measure_ne_top P A)).mp h4
  filter_upwards [ae_iff.mpr (show P {ω | ¬ ω ∉ A} = 0 by simpa using hz)] with ω hω hw
  exact lt_of_not_ge fun he => hω ⟨hw,he⟩

/-- Repeated successes of observable endpoint tests force the target path
event, provided each successful test gives a fixed positive chance of it
conditionally on its skeleton. -/
theorem skeletonFilter_hit (hy : Measurable Y) (hu : ∀ i, IsOpen (U i))
    {E : Set Path} (he : MeasurableSet E) {p : ℝ} (hp : 0 < p) (c D : ℝ)
    (hl : ∀ (b : ChainRow k → Bool) (j : ℕ) (l : ChainRow k → ℤ) (q : ChainRow k → ℚ),
      skeletonCells U b j l q →
      ∀ A : Set Ω, MeasurableSet[skeletonFilter hy U b j] A →
      A ⊆ {ω | skeletonTest (fun t => Y ω (projIcc 0 1 zero_le_one t)) c D b j l} →
      p * P.real A ≤ P.real (A ∩ (Y ⁻¹' E))) :
    ∀ᵐ ω ∂P, (∃ b : ChainRow k → Bool, ∃ᶠ j in atTop, ∃ l q,
      skeletonCells U b j l q ∧
      skeletonTest (fun t => Y ω (projIcc 0 1 zero_le_one t)) c D b j l) → Y ω ∈ E := by
  let F := fun b j => P[(Y ⁻¹' E).indicator (fun _ => (1:ℝ)) | skeletonFilter hy U b j]
  have h1 : ∀ᵐ ω ∂P, ∀ b j l q, skeletonCells U b j l q →
      skeletonTest (fun t => Y ω (projIcc 0 1 zero_le_one t)) c D b j l →
      p/2 < F b j ω := by
    refine ae_all_iff.mpr fun b => ae_all_iff.mpr fun j =>
      ae_all_iff.mpr fun l => ae_all_iff.mpr fun q => ?_
    by_cases hc : skeletonCells U b j l q
    · have h2 := conditional_test ((skeletonFilter hy U b).le j) (hy he)
        (hc.test_meas hy c D) hp (hl b j l q hc)
      filter_upwards [h2] with ω hw _ using hw
    exact Eventually.of_forall fun _ h => (hc h).elim
  filter_upwards [h1,ae_all_iff.mpr fun b =>
    skeletonFilter_converges (P := P) hy hu b he] with ω hω hlim
  rintro ⟨b,hb⟩
  by_contra hn
  have hv : Tendsto (fun j => F b j ω) atTop (𝓝 0) := by
    have h2 := hlim b
    rw [indicator_of_notMem (show ω ∉ Y ⁻¹' E from hn)] at h2
    exact h2
  obtain ⟨j,⟨l,q,hc,ht⟩,hj⟩ := (hb.and_eventually (hv.eventually_lt_const (half_pos hp))).exists
  exact (hω b j l q hc ht).not_ge hj.le

end OracleCount.PseudoRegular
