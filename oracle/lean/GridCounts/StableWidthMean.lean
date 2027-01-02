module
public import GridCounts.VisitBlock
public import GridCounts.ConeSampleExample
import Mathlib.Tactic

/-! # Integrating the two dyadic visit bounds

For oracle/notes/ratio-one-general.md §8, zero-price stability.
The visit factors have uniformly bounded first moments. On the
exceptional set use the deterministic length bound R/b and choose
the coupling so that this contribution has expectation at most one.
-/

open Set MeasureTheory Real Filter OracleCount.Dyadic
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

open ProbabilityTheory

theorem stable_width_root :
    ∃ A > (0:ℝ), ∀ {n m k : ℕ}, 1 ≤ n → k < 2 → 1 ≤ (n:ℝ)*width (1+m) →
      ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {Z : Ω → Fin n → ℝ},
        MeasurePreserving Z μ (iidLaw linearLaw n) →
        ∃ U : Ω → ℝ, Integrable U μ ∧ (∫ ω, U ω ∂μ) ≤ A ∧ (∀ ω, 0 ≤ U ω) ∧
          ∀ᵐ ω ∂μ, BlockVisits (sampleTimes n (Z ω)) 1 k m (U ω) := by
  obtain ⟨A,hA,h⟩ := visit_block
  refine ⟨1+A,by positivity,?_⟩
  intro n m k hn hk hm Ω _ μ Z hZ
  have ht : 0 < cubeTime n := by unfold cubeTime; positivity
  obtain ⟨U,hu,hU,hi,hb,ha⟩ := h n 1 k m _ ht (cubeTime_cube n).symm le_rfl
    (by simpa using hk) hm
  have he (z) : U z ≤ 1 + U z ^ 4 := by
    rcases le_total (U z) 1 with hz|hz
    · exact hz.trans (le_add_of_nonneg_right (by positivity))
    · exact (le_self_pow₀ hz (by decide : (4:ℕ) ≠ 0)).trans (le_add_of_nonneg_left zero_le_one)
  have hj := (integrable_const (μ := iidLaw linearLaw n) (1:ℝ)).add hi
  have hi' : Integrable U (iidLaw linearLaw n) := hj.mono' hu.aestronglyMeasurable
    (.of_forall fun z => by rw [Real.norm_of_nonneg (hU z)]; exact he z)
  refine ⟨U ∘ Z,hZ.hasLaw.integrable_comp hi',?_,fun ω => hU (Z ω),
    hZ.quasiMeasurePreserving.ae ha⟩
  rw [hZ.hasLaw.integral_comp hi'.aestronglyMeasurable]
  refine (integral_mono hi' hj he).trans ?_
  rw [integral_add' (integrable_const _) hi,integral_const,probReal_univ,one_smul]
  exact add_le_add_right hb _

theorem stable_width_integral {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {E : Set Ω} {P U V : Ω → ℝ} {D R b A : ℝ} {m : ℕ}
    (hb : 0 < b) (hR : b ≤ R) (hD : 0 ≤ D) (hA : 0 ≤ A) (hm : (2:ℝ)^m ≤ R/b)
    (he : MeasurableSet E) (hE : μ.real E ≤ b/R)
    (hp : AEStronglyMeasurable P μ) (h₀ : ∀ ω, 0 ≤ P ω) (h₁ : ∀ ω, P ω ≤ R/b)
    (hi : Integrable U μ) (hu : (∫ ω, U ω ∂μ) ≤ A) (hU : ∀ ω, 0 ≤ U ω)
    (hj : Integrable V μ) (hv : (∫ ω, V ω ∂μ) ≤ A) (hV : ∀ ω, 0 ≤ V ω)
    (ha : ∀ᵐ ω ∂μ, ω ∉ E → P ω ≤ D*(U ω+V ω)*√((2:ℝ)^m)) :
    Integrable P μ ∧ (∫ ω, P ω ∂μ) ≤ ((1+D*(A+A))*√R)/√b := by
  have hr := hb.trans_le hR
  have hc : Integrable P μ := (integrable_const (R/b)).mono' hp (.of_forall fun ω =>
    by rw [Real.norm_of_nonneg (h₀ ω)]; exact h₁ ω)
  have hf := ((hi.add hj).const_mul D).mul_const (√((2:ℝ)^m))
  have hg := (integrable_const (μ := μ) (R/b)).indicator he
  refine ⟨hc,(integral_mono_ae hc (hf.add hg) ?_).trans ?_⟩
  · filter_upwards [ha] with ω hw
    by_cases h : ω ∈ E
    · simp only [Pi.add_apply,indicator_of_mem h]
      have := hU ω
      have := hV ω
      exact (h₁ ω).trans (le_add_of_nonneg_left (by positivity))
    · simp only [Pi.add_apply,indicator_of_notMem h,add_zero]
      exact hw h
  · rw [integral_add' hf hg,integral_mul_const,integral_const_mul,integral_add' hi hj,
      integral_indicator_const _ he,smul_eq_mul]
    have h₁' : μ.real E * (R/b) ≤ 1 := by
      refine (mul_le_mul_of_nonneg_right hE (by positivity : 0 ≤ R/b)).trans_eq ?_
      field_simp
    have h₂ : 1 ≤ √(R/b) := one_le_sqrt.mpr ((one_le_div hb).mpr hR)
    calc
      _ ≤ D*(A+A)*√(R/b) + √(R/b) := by
        apply add_le_add _ (h₁'.trans h₂)
        exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add hu hv) hD)
          (sqrt_nonneg _)).trans (mul_le_mul_of_nonneg_left (sqrt_le_sqrt hm) (by positivity))
      _ = _ := by rw [sqrt_div hr.le]; ring

end OracleCount.GridCone
