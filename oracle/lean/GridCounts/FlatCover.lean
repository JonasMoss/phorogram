module
public import GridCounts.FlatGaps
public import GridCounts.VisitWindow
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Tactic

/-! # Comparing windows with both flat and short gaps

For oracle/notes/ratio-one-general.md, §3, Corollary 3.
At price zero the flat part costs O(δ^(8/15) J). The window
constant can depend on δ. The flat and short gap constants are
chosen before δ and before the cover.
-/

open MeasureTheory Set Real Filter Asymptotics
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

private theorem cover_two_parts {K A B : Set ℝ} {u v : ℝ} (hK : K.Finite)
    (hc : K ⊆ A ∪ B) (ha : ((K ∩ A).ncard:ℝ) ≤ u) (hb : ((K ∩ B).ncard:ℝ) ≤ v) :
    (K.ncard:ℝ) ≤ u + v := by
  have he : K = (K ∩ A) ∪ (K ∩ B) := by rw [← inter_union_distrib_left, inter_eq_self_of_subset_left hc]
  have hle := ncard_le_ncard he.subset ((hK.inter_of_left A).union (hK.inter_of_left B))
  refine le_trans (Nat.cast_le.mpr (hle.trans (ncard_union_le _ _))) ?_
  rw [Nat.cast_add]
  exact add_le_add ha hb

theorem sample_windows_flat {f : ℝ → ℝ} [IsProbabilityMeasure (densLaw f)]
    {T G : ℕ → ℝ} {D : ℝ}
    (hf : ContDiffOn ℝ 1 f (Icc 0 1)) (hp : ∀ x ∈ Icc (0:ℝ) 1, 0 < f x)
    (h : SampleRegime T G)
    (hsmall : (fun n => (G n/T n)^((4:ℝ)/5)*log (G n/T n)) =o[atTop] T)
    (hD : 0 ≤ D) :
    ∃ C F : ℝ, 0 ≤ C ∧ 0 ≤ F ∧ ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 →
      ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop, ∀ {k m p : ℕ} {a R : ℝ}
        (W : Fin k → SampleWindow n (T n) (G n) a δ R f) (L U : Fin m → ℝ) (A B : Fin p → ℝ),
        0 < R → (∀ i j, i < j → (W i).U ≤ (W j).L) →
        (∀ i, 0 ≤ L i ∧ L i ≤ U i ∧ U i ≤ 1) →
        (∀ i j, i < j → B i ≤ A j) →
        (∀ i, 0 ≤ A i ∧ B i ≤ 1 ∧ flatLength δ ≤ T n*(B i-A i) ∧ BoundedSlope (A i) (B i) (3*δ) f) →
        Icc 0 1 \ (⋃ i, Icc (W i).L (W i).U) ⊆ (⋃ i, Icc (L i) (U i)) ∪ (⋃ i, Icc (A i) (B i)) →
        ∃ err : (Fin n → ℝ) → ℝ, Integrable err (iidLaw (densLaw f) n) ∧
          (∫ z, |err z| ∂iidLaw (densLaw f) n) ≤
            (K/(2*R) + F*δ^((8:ℝ)/15))*(T n*(G n/T n)^((1:ℝ)/5)) +
              (∑ i, (1 + T n*(U i-L i)))*(C*(G n/T n)^((1:ℝ)/5)) ∧
          ∀ z q x j, BestPath (latticeSites a (1/G n)) (windowFee z (T n) (G n) q 0) x j →
            x '' Iic j ⊆ Icc 0 1 → (∀ i, BoundedSlope (L i) (U i) D q) →
            (∀ i, BoundedSlope (A i) (B i) (3*δ) q) →
            (∀ i, let v := W i
              WindowFit z (T n) (G n) 0 a v.A v.B v.L v.U v.σ q 0 x j) →
            (∑ i, (↑(sInf ((W i).counts z q 0)) : ℝ)) - err z ≤ j ∧
              (j : ℝ) ≤ (∑ i, (↑(sSup ((W i).counts z q 0)) : ℝ)) + err z := by
  obtain ⟨C,hC,hg⟩ := sample_gap_count hf hp h hsmall hD le_rfl
  obtain ⟨F,hF,hflat⟩ := sample_flat_gaps hf.continuousOn hp h hsmall
  refine ⟨C,F,hC,hF,?_⟩
  intro δ hd hd1
  obtain ⟨K,hK,hw⟩ := sample_windows hf hp hd h hsmall le_rfl
  refine ⟨K,hK,?_⟩
  filter_upwards [hw,hg,hflat hd hd1] with n hw hg hflat
  intro k m p a R W L U A B hR hsep hl hfsep hAB hc
  obtain ⟨b,hb,hi,hm,hgap⟩ := hg (a := a) L U hl
  obtain ⟨u,hu,hui,hum,hrest⟩ := hflat (a := a) A B hfsep hAB
  have hsum := add_le_add hm hum
  rw [← integral_add hi hui] at hsum
  obtain ⟨err,he,hei,hem⟩ := hw W (fun z => b z + u z) hR hsep
    (fun z => add_nonneg (hb z) (hu z)) (hi.add hui) hsum
  refine ⟨err,hei,hem.trans_eq (by ring),?_⟩
  intro z q x j hx hsub hs hs' hfit
  refine he z q 0 x j hx hfit (cover_two_parts (((finite_Iic j).image x).subset sdiff_subset)
    (fun y hy => hc ⟨hsub hy.1,hy.2⟩) ?_ ?_)
  · exact hgap z x j _ (inter_subset_left.trans sdiff_subset) inter_subset_right
      (fun i => ⟨q,0,hs i,by simp,hx⟩)
  · exact hrest z x j _ (inter_subset_left.trans sdiff_subset) inter_subset_right
      (fun i => ⟨q,0,hs' i,by simp,hx⟩)

end OracleCount.GridCone
