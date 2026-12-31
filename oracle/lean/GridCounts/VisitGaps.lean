module
public import GridCounts.VisitLength
import CountClt.Covariance
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic

/-! # The uncovered count on a finite family of intervals

For oracle/notes/ratio-one-general.md, §3, Corollary 3.
Charge each gap its natural length plus one. A single random bound
applies to every subset of knots covered by the gaps.
-/

open MeasureTheory Set Real Filter OracleCount.Dyadic
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open Asymptotics

theorem visit_density_slope {f : ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (Icc 0 1)) :
    ∃ E : ℝ, BoundedSlope 0 1 E f := by
  have hc := (hf.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl).abs
  obtain ⟨D,hD⟩ := (isCompact_Icc.image_of_continuousOn hc).bddAbove
  refine ⟨max 0 D,le_max_left _ _,hf.continuousOn,
    (hf.differentiableOn one_ne_zero).mono Ioo_subset_Icc_self,?_⟩
  intro x hx
  have he : |derivWithin f (Icc 0 1) x| ≤ D :=
    hD (mem_image_of_mem _ (Ioo_subset_Icc_self hx))
  rw [derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)] at he
  exact le_max_of_le_right he

theorem visit_mean {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {V : Ω → ℝ} {Q : ℝ} (hQ : 0 ≤ Q) (hv : Measurable V)
    (hi : Integrable (fun z => V z ^ 2) P) (hm : (∫ z, V z ^ 2 ∂P) ≤ Q^2) :
    Integrable V P ∧ (∫ z, V z ∂P) ≤ Q := by
  have hv' := (memLp_two_iff_integrable_sq hv.aestronglyMeasurable).mpr hi
  have h := CLT.cauchy_schwarz hv' (memLp_const (1:ℝ))
  simp only [mul_one,one_pow,integral_const,probReal_univ,one_smul] at h
  exact ⟨hv'.integrable (by norm_num),le_of_sq_le_sq (h.trans hm) hQ⟩

theorem visit_gap_union {n p j : ℕ} {T G a D β₀ : ℝ} {L U : Fin p → ℝ}
    {x : ℕ → ℝ} {K : Set ℝ} {z : Fin n → ℝ} (hg : 0 < G)
    (hx : K ⊆ x '' Iic j) (hcov : K ⊆ ⋃ i, Icc (L i) (U i))
    (hfit : ∀ i, VisitFit z T G a (L i) (U i) D β₀ x j) :
    (K.ncard:ℝ) ≤ ∑ i, visitMax n T G a (L i) (U i) D β₀ z := by
  have hs := ncard_le_ncard (subset_inter hx hcov) (((finite_Iic j).image x).inter_of_left _)
  rw [inter_iUnion] at hs
  refine (Nat.cast_le.mpr (hs.trans (ncard_iUnion_le_of_fintype _))).trans ?_
  rw [Nat.cast_sum]
  exact Finset.sum_le_sum fun i _ => (hfit i).le_visitMax hg

theorem sample_gap_count {f : ℝ → ℝ} [IsProbabilityMeasure (densLaw f)]
    {T G : ℕ → ℝ} {D β₀ : ℝ}
    (hf : ContDiffOn ℝ 1 f (Icc 0 1)) (hp : ∀ x ∈ Icc (0:ℝ) 1, 0 < f x)
    (h : SampleRegime T G)
    (hsmall : (fun n => (G n/T n)^((4:ℝ)/5)*log (G n/T n)) =o[atTop] T)
    (hD : 0 ≤ D) (hβ : 0 ≤ β₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ {a : ℝ} {m : ℕ} (L U : Fin m → ℝ),
      (∀ i, 0 ≤ L i ∧ L i ≤ U i ∧ U i ≤ 1) →
      ∃ b : (Fin n → ℝ) → ℝ, (∀ z, 0 ≤ b z) ∧ Integrable b (iidLaw (densLaw f) n) ∧
        (∫ z, b z ∂iidLaw (densLaw f) n) ≤
          (∑ i, (1 + T n*(U i-L i)))*(C*(G n/T n)^((1:ℝ)/5)) ∧
        ∀ z x j (K : Set ℝ), K ⊆ x '' Iic j → K ⊆ ⋃ i, Icc (L i) (U i) →
          (∀ i, VisitFit z (T n) (G n) a (L i) (U i) D β₀ x j) → (K.ncard:ℝ) ≤ b z := by
  obtain ⟨E,hs⟩ := visit_density_slope hf
  obtain ⟨C,hC,hcount⟩ := sample_count_interval hf.continuousOn hp h hsmall hD hs.nonneg hβ
  refine ⟨C,hC,?_⟩
  filter_upwards [h.root,h.size,hcount] with n ht hg hc
  intro a m L U hl
  let V (i : Fin m) := visitMax n (T n) (G n) a (L i) (U i) D β₀
  have hmean (i) : Integrable (V i) (iidLaw (densLaw f) n) ∧
      (∫ z, V i z ∂iidLaw (densLaw f) n) ≤
        (1 + T n*(U i-L i))*(C*(G n/T n)^((1:ℝ)/5)) := by
    obtain ⟨ha,hle,hb⟩ := hl i
    obtain ⟨hi,hm⟩ := hc (a := a) ha hle hb (hs.restrict ha hb)
    have hw := sub_nonneg.mpr hle
    exact visit_mean (by positivity) (visitMax_meas hg) hi hm
  refine ⟨fun z => ∑ i, V i z,fun z => Finset.sum_nonneg fun _ _ => visitMax_nonneg z,
    integrable_finsetSum _ (fun i _ => (hmean i).1),?_,?_⟩
  · rw [integral_finsetSum _ (fun i _ => (hmean i).1),Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => (hmean i).2
  exact fun _ _ _ _ hx hcov hfit => visit_gap_union hg hx hcov hfit

end OracleCount.GridCone
