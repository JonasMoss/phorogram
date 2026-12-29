module
public import GridCounts.StableWidthPeak
public import GridCounts.StableWidthEnergy
import Mathlib.Tactic

/-! # Brownian scaling for the width maximum

For oracle/notes/ratio-one-general.md §8, zero-price stability.
Both maxima are functions of finitely many coordinates. This
requires only the pre-Brownian law on the coupling space and no
joint measurability assumption for an uncountable time index.
-/

open Set MeasureTheory Real Filter OracleCount.Dyadic
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

open scoped NNReal
open ProbabilityTheory OracleCount.Penalised.Local

theorem widthPeak_law {S : Set ℝ} {L : ℝ} (hs : (S ∩ Icc 0 L).Finite) (hL : 0 < L) (b : ℝ)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hw : IsPreBrownianReal W μ) :
    IdentDistrib (fun p => widthPeak hs b (linePath p))
      (fun ω => widthPeak hs b (widthScaled L (fun t => W t ω))) lineLaw μ := by
  let I := hs.toFinset.image Real.toNNReal
  let lift (z : I → ℝ) (t : ℝ) := if h : t.toNNReal ∈ I then z ⟨t.toNNReal,h⟩ else 0
  have hl (z : I → ℝ) (t) (ht : t ∈ S ∩ Icc 0 L) :
      ∃ h, lift z t = z ⟨t.toNNReal,h⟩ := by
    have hm : t.toNNReal ∈ I := Finset.mem_image.mpr ⟨t,hs.mem_toFinset.mpr ht,rfl⟩
    exact ⟨hm,by simp [lift,hm]⟩
  have hm : Measurable lift := by
    refine measurable_pi_iff.mpr fun t => ?_
    by_cases h : t.toNNReal ∈ I
    · simp only [lift,dite_eq_left h]
      exact measurable_pi_apply _
    · simp only [lift,dite_eq_right h]
      exact measurable_const
  have hc : L.toNNReal⁻¹ ≠ 0 := inv_ne_zero (Real.toNNReal_pos.mpr hL).ne'
  have hd := (((linePath_brownian 0).toIsPreBrownianReal.hasLaw I).identDistrib
    ((hw.smul hc).hasLaw I)).comp ((widthPeak_measurable hs b).comp hm)
  have h₁ : (fun p : Path × Path => widthPeak hs b (linePath p)) =
      (widthPeak hs b ∘ lift) ∘ (fun p => I.restrict (fun t => linePath p (0+t) - linePath p 0)) := by
    funext p
    symm
    refine widthPeak_congr hs b (c := -linePath p 0) ?_
    intro t ht
    obtain ⟨h,he⟩ := hl (I.restrict (fun t => linePath p (0+t) - linePath p 0)) t ht
    rw [he]
    simp [Real.coe_toNNReal _ ht.2.1,sub_eq_add_neg]
  have h₂ : (fun ω => widthPeak hs b (widthScaled L (fun t => W t ω))) =
      (widthPeak hs b ∘ lift) ∘ (fun ω =>
        I.restrict (fun t => (√(L.toNNReal⁻¹:ℝ≥0))⁻¹ * W (L.toNNReal⁻¹*t) ω)) := by
    funext ω
    symm
    refine widthPeak_congr hs b (c := 0) ?_
    intro t ht
    obtain ⟨h,he⟩ := hl (I.restrict (fun s =>
      (√(L.toNNReal⁻¹:ℝ≥0))⁻¹ * W (L.toNNReal⁻¹*s) ω)) t ht
    have heq : L.toNNReal⁻¹*t.toNNReal = (t/L).toNNReal := by
      apply NNReal.eq
      rw [NNReal.coe_mul,NNReal.coe_inv,Real.coe_toNNReal _ hL.le,Real.coe_toNNReal _ ht.2.1,
        Real.coe_toNNReal _ (div_nonneg ht.2.1 hL.le),div_eq_inv_mul]
    rw [he]
    simp only [Finset.restrict_def,widthScaled,heq,NNReal.coe_inv,
      Real.coe_toNNReal _ hL.le,sqrt_inv,inv_inv,add_zero]
  rw [h₁,h₂]
  exact hd

end OracleCount.GridCone
