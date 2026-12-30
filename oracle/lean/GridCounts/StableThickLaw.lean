module
public import GridCounts.StableWidthPeak
public import GridCounts.StableWidthEnergy
import Mathlib.Tactic

/-! # Brownian scaling for geometric tests on full routes

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
A geometric test can use any part of the knot list. Its failure for
a route below the cost cutoff is observable from finitely many edges.
-/

open Set MeasureTheory Real Filter OracleCount.Dyadic
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

open scoped NNReal
open ProbabilityTheory OracleCount.Penalised.Local

variable {S : Set ℝ} {L : ℝ}

def thickFail (S : Set ℝ) (L : ℝ) (P : (ℕ → ℝ) → ℕ → Prop) : Set (ℝ → ℝ) :=
  {W | ∃ x j, Route S 0 L x j ∧ P x j ∧
    pathCost (fee W id 0) x 0 j ≤ fee W id 0 0 L + 1/4}

theorem measurableSet_thickFail (hs : (S ∩ Icc 0 L).Finite) (P : (ℕ → ℝ) → ℕ → Prop) :
    MeasurableSet (thickFail S L P) := by
  have := (edgeFamily_finite hs P).to_subtype
  have he : thickFail S L P = ⋃ e : edgeFamily S 0 L P,
      {W : ℝ → ℝ | ∑ p ∈ e.val, fee W id 0 p.1 p.2 ≤ fee W id 0 0 L + 1/4} := by
    ext W
    rw [mem_iUnion]
    constructor
    · rintro ⟨x,j,hx,hp,hc⟩
      refine ⟨⟨_,x,j,hx,hp,rfl⟩,?_⟩
      change (∑ p ∈ routeEdges x j, fee W id 0 p.1 p.2) ≤ _
      rwa [hx.sum_edges]
    · rintro ⟨⟨_,x,j,hx,hp,rfl⟩,hc⟩
      refine ⟨x,j,hx,hp,?_⟩
      rwa [← hx.sum_edges]
  rw [he]
  refine MeasurableSet.iUnion fun e => ?_
  unfold fee energy
  exact measurableSet_le (Finset.measurable_sum _ fun _ _ => by fun_prop) (by fun_prop)

theorem thickFail_congr {W W' : ℝ → ℝ} (P : (ℕ → ℝ) → ℕ → Prop) {c : ℝ}
    (he : ∀ a ∈ S ∩ Icc 0 L, W' a = W a + c) :
    W' ∈ thickFail S L P ↔ W ∈ thickFail S L P := by
  have hc (a) (ha : a ∈ S ∩ Icc 0 L) (t) (ht : t ∈ S ∩ Icc 0 L) :
      fee W' id 0 a t = fee W id 0 a t := by
    simp only [fee,energy,he a ha,he t ht,add_sub_add_right_eq_sub]
  constructor <;> rintro ⟨x,j,hx,hp,hb⟩ <;> refine ⟨x,j,hx,hp,?_⟩
  all_goals
    have h₀ : 0 ∈ S ∩ Icc 0 L := hx.left ▸ hx.site (Nat.zero_le _)
    have h₁ : L ∈ S ∩ Icc 0 L := hx.right ▸ hx.site le_rfl
    simpa only [hc _ h₀ _ h₁,hx.cost_eq (fun a ha t ht _ => hc a ha t ht)] using hb

theorem thickFail_law (hs : (S ∩ Icc 0 L).Finite) (hL : 0 < L) (P : (ℕ → ℝ) → ℕ → Prop)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hw : IsPreBrownianReal W μ) :
    lineLaw.real {p | linePath p ∈ thickFail S L P} =
      μ.real {ω | widthScaled L (fun t => W t ω) ∈ thickFail S L P} := by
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
    ((hw.smul hc).hasLaw I)).comp hm
  have h₁ : {p | linePath p ∈ thickFail S L P} =
      {p | lift (I.restrict (fun t => linePath p (0+t) - linePath p 0)) ∈ thickFail S L P} := by
    ext p
    symm
    refine thickFail_congr P (c := -linePath p 0) ?_
    intro t ht
    obtain ⟨h,he⟩ := hl (I.restrict (fun t => linePath p (0+t) - linePath p 0)) t ht
    rw [he]
    simp [Real.coe_toNNReal _ ht.2.1,sub_eq_add_neg]
  have h₂ : {ω | widthScaled L (fun t => W t ω) ∈ thickFail S L P} =
      {ω | lift (I.restrict (fun t => (√(L.toNNReal⁻¹:ℝ≥0))⁻¹ * W (L.toNNReal⁻¹*t) ω))
        ∈ thickFail S L P} := by
    ext ω
    symm
    refine thickFail_congr P (c := 0) ?_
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
  exact congrArg ENNReal.toReal (hd.measure_mem_eq (measurableSet_thickFail hs P))

end OracleCount.GridCone
