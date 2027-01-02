module
public import GridCounts.FlatFixed
public import GridCounts.VisitGaps
public import GridCounts.WindowSum
import Mathlib.Tactic

/-! # Total charge for disjoint flat intervals

For oracle/notes/ratio-one-general.md, §3, Corollary 3.
The sum of lengths is at most one even if the number of flat
intervals grows. Each interval must contain one full block.
-/

open MeasureTheory Set Real Filter Asymptotics
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

private theorem flat_total_length {p : ℕ} {L U : Fin p → ℝ}
    (hsep : ∀ i j, i < j → U i ≤ L j) (hl : ∀ i, 0 ≤ L i ∧ L i ≤ U i ∧ U i ≤ 1) :
    ∑ i, (U i-L i) ≤ 1 := by
  have hs : (⋃ i, Ioc (L i) (U i)) ⊆ Ioc (0:ℝ) 1 :=
    iUnion_subset fun i => Ioc_subset_Ioc (hl i).1 (hl i).2.2
  have hm := measureReal_mono (μ := volume) hs
  rw [measureReal_iUnion_fintype (window_disjoint_Ioc hsep) (fun _ => measurableSet_Ioc),
    Real.volume_real_Ioc_of_le zero_le_one,sub_zero] at hm
  exact (Finset.sum_congr rfl fun i _ => (Real.volume_real_Ioc_of_le (hl i).2.1).symm).le.trans hm

theorem sample_flat_gaps {f : ℝ → ℝ} [IsProbabilityMeasure (densLaw f)]
    {T G : ℕ → ℝ} (hf : ContinuousOn f (Icc 0 1)) (hp : ∀ x ∈ Icc (0:ℝ) 1, 0 < f x)
    (h : SampleRegime T G)
    (hsmall : (fun n => (G n/T n)^((4:ℝ)/5)*log (G n/T n)) =o[atTop] T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 → ∀ᶠ n in atTop,
      ∀ {a : ℝ} {p : ℕ} (L U : Fin p → ℝ), (∀ i j, i < j → U i ≤ L j) →
      (∀ i, 0 ≤ L i ∧ U i ≤ 1 ∧ flatLength δ ≤ T n*(U i-L i) ∧ BoundedSlope (L i) (U i) (3*δ) f) →
      ∃ b : (Fin n → ℝ) → ℝ, (∀ z, 0 ≤ b z) ∧ Integrable b (iidLaw (densLaw f) n) ∧
        (∫ z, b z ∂iidLaw (densLaw f) n) ≤ C*δ^((8:ℝ)/15)*(T n*(G n/T n)^((1:ℝ)/5)) ∧
        ∀ z x j (K : Set ℝ), K ⊆ x '' Iic j → K ⊆ ⋃ i, Icc (L i) (U i) →
          (∀ i, VisitFit z (T n) (G n) a (L i) (U i) (3*δ) 0 x j) → (K.ncard:ℝ) ≤ b z := by
  obtain ⟨x,hx,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr zero_le_one) hf
  obtain ⟨M,hmax⟩ := (isCompact_Icc.image_of_continuousOn hf).bddAbove
  have hlo : ∀ y ∈ Icc (0:ℝ) 1, f x ≤ f y := fun _ hy => hmin hy
  have hhi : ∀ y ∈ Icc (0:ℝ) 1, f y ≤ M := fun _ hy => hmax (mem_image_of_mem f hy)
  obtain ⟨C,hC,hc⟩ := sample_flat_count (hp x hx) (hhi x hx)
  refine ⟨C,hC,?_⟩
  intro δ hd hd1
  filter_upwards [h.root,h.size,hc h hsmall hd hd1] with n ht hg hn
  intro a p L U hsep hl
  have hw (i) : 0 ≤ U i-L i :=
    nonneg_of_mul_nonneg_right ((zero_le_one.trans (flat_units hd hd1).1).trans (hl i).2.2.1) ht
  let V (i : Fin p) := visitMax n (T n) (G n) a (L i) (U i) (3*δ) 0
  have hmean (i) : Integrable (V i) (iidLaw (densLaw f) n) ∧
      (∫ z, V i z ∂iidLaw (densLaw f) n) ≤
        C*δ^((8:ℝ)/15)*(U i-L i)*(T n*(G n/T n)^((1:ℝ)/5)) := by
    obtain ⟨ha,hb,hlen,hs⟩ := hl i
    obtain ⟨hi,hm⟩ := hn (a := a) hf hlo hhi ha hb hlen hs
    have := hw i
    exact visit_mean (by positivity) (visitMax_meas hg) hi hm
  refine ⟨fun z => ∑ i, V i z,fun z => Finset.sum_nonneg fun _ _ => visitMax_nonneg z,
    integrable_finsetSum _ (fun i _ => (hmean i).1),?_,?_⟩
  · rw [integral_finsetSum _ (fun i _ => (hmean i).1)]
    refine (Finset.sum_le_sum fun i _ => (hmean i).2).trans ?_
    rw [← Finset.sum_mul,← Finset.mul_sum]
    have hlen := flat_total_length hsep fun i => ⟨(hl i).1,sub_nonneg.mp (hw i),(hl i).2.1⟩
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity) hlen) (by positivity)
  exact fun _ _ _ _ hx hcov hfit => visit_gap_union hg hx hcov hfit

end OracleCount.GridCone
