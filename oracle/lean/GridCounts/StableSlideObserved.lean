module
public import GridCounts.StableSlidePair
public import GridCounts.StableSlideReady
public import GridCounts.StableSlideRoute
public import GridCounts.StableSlideBridge
import Mathlib.Tactic

/-! # Observing endpoint slides from the exterior trace

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
The exterior trace preserves all height increments on the exterior
grid. Center the candidate height by the same constant to preserve
its two adjacent costs and the lower bound for every move.
-/

open Set
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {S : Set ℝ} {l r D γ b c h p a d s : ℝ} {w : Path × Path}

private theorem segment_center {W W' : ℝ → ℝ} {z : ℝ}
    (he : ∀ v ∈ S ∩ Icc l r, W' v = W v - z) :
    segmentValue S l r (fee W' id 0) = segmentValue S l r (fee W id 0) := by
  have hf (u) (hu : u ∈ S ∩ Icc l r) (v) (hv : v ∈ S ∩ Icc l r) (_ : u < v) :
      fee W' id 0 u v = fee W id 0 u v := by
    simp only [fee,energy,he _ hu,he _ hv,sub_sub_sub_cancel_right]
  unfold segmentValue
  apply congrArg sInf
  ext y
  rw [mem_routeCosts,mem_routeCosts]
  constructor <;> rintro ⟨x,j,hx,_,rfl⟩ <;> refine ⟨x,j,hx,trivial,?_⟩ <;> rw [hx.cost_eq hf]

private theorem trace_center (hbc : b < c) (hout : ∀ v ∈ S ∩ Icc 0 r, v ≤ b ∨ c ≤ v)
    (w : Path × Path) (v : ℝ) (hv : v ∈ S ∩ Icc 0 r) :
    outsideTrace b c w v = linePath w v - linePath w 0 := by
  rcases hout v hv with h|h
  · exact outsideTrace_of_le hv.2.1 h c w
  · exact outsideTrace_of_ge hbc h w

private theorem slideValue_trace (hbc : b < c) (hout : ∀ v ∈ S ∩ Icc 0 r, v ≤ b ∨ c ≤ v)
    (ha : a ∈ S ∩ Icc 0 r) (hd : d ∈ S ∩ Icc 0 r) (w : Path × Path) (p : ℝ) :
    slideValue S 0 r (outsideTrace b c w) a d p (linePath w p - linePath w 0) =
      slideValue S 0 r (linePath w) a d p (linePath w p) := by
  have he := trace_center hbc hout w
  have hl : S ∩ Icc 0 a ⊆ S ∩ Icc 0 r :=
    inter_subset_inter_right _ (Icc_subset_Icc le_rfl ha.2.2)
  have hr : S ∩ Icc d r ⊆ S ∩ Icc 0 r :=
    inter_subset_inter_right _ (Icc_subset_Icc hd.2.1 le_rfl)
  simp only [slideValue,segment_center he,
    segment_center (fun v hv => he v (hl hv)),segment_center (fun v hv => he v (hr hv)),
    he _ ha,he _ hd,sub_sub_sub_cancel_right]

theorem slideFloor.trace (hx : slideFloor S 0 r γ (linePath w) p (linePath w p))
    (hbc : b < c) (hout : ∀ v ∈ S ∩ Icc 0 r, v ≤ b ∨ c ≤ v) :
    slideFloor S 0 r γ (outsideTrace b c w) p (linePath w p - linePath w 0) := by
  intro a ha d hd hap hpd
  rw [slideValue_trace hbc hout ha hd]
  exact hx a ha d hd hap hpd

theorem FreeSlide.trace (hx : FreeSlide S 0 r D γ (linePath w) p (linePath w p) a d s)
    (hbc : b < c) (hout : ∀ v ∈ S ∩ Icc 0 r, v ≤ b ∨ c ≤ v) :
    FreeSlide S 0 r D γ (outsideTrace b c w) p (linePath w p - linePath w 0) a d s := by
  refine ⟨hx.left,hx.right,hx.before,hx.gap,hx.long,?_,?_,hx.lower.trace hbc hout⟩
  · rw [trace_center hbc hout w _ hx.right,sub_sub_sub_cancel_right]
    exact hx.slope
  · rw [slideValue_trace hbc hout hx.left hx.right]
    exact hx.cost

theorem SlideSite.trace (hx : SlideSite S 0 r D γ (linePath w) p (linePath w p) a d s)
    (hbc : b < c) (hout : ∀ v ∈ S ∩ Icc 0 r, v ≤ b ∨ c ≤ v) :
    SlideSite S 0 r D γ (outsideTrace b c w) p (linePath w p - linePath w 0) a d s := by
  refine (hx.freeSlide.trace hbc hout).slideSite hx.short hx.upper ?_
  rw [trace_center hbc hout w _ hx.left,sub_sub_sub_cancel_right]
  exact hx.turn

theorem SlideSite.observed (hx : SlideSite S 0 r D γ (linePath w) p (linePath w p) a d s)
    (hb : 0 ≤ b) (hbc : b < c) (hout : ∀ v ∈ S ∩ Icc 0 r, v ≤ b ∨ c ≤ v)
    (hD : 0 < D) (hh : 0 < h) (hv : h*(|s-edgeSlope (linePath w) b c|+D/8)^2 ≤ 1) :
    (outsideTrace b c w,linePath w p - linePath w 0) ∈ slideReady S 0 r D γ b c h p := by
  apply (hx.trace hbc hout).ready hD hh
  have he : edgeSlope (outsideTrace b c w) b c = edgeSlope (linePath w) b c := by
    rw [edgeSlope,edgeSlope,outsideTrace_of_le hb le_rfl,outsideTrace_of_ge hbc le_rfl,
      sub_sub_sub_cancel_right]
  rwa [he]

private theorem pairValue_trace (hbc : b < c) (hout : ∀ v ∈ S ∩ Icc 0 r, v ≤ b ∨ c ≤ v)
    (ha : a ∈ S ∩ Icc 0 r) (hd : d ∈ S ∩ Icc 0 r) (w : Path × Path) (p q : ℝ) :
    pairValue S 0 r (outsideTrace b c w) a d p q (linePath w p - linePath w 0) (linePath w q - linePath w 0) =
      pairValue S 0 r (linePath w) a d p q (linePath w p) (linePath w q) := by
  have he := trace_center hbc hout w
  have hl : S ∩ Icc 0 a ⊆ S ∩ Icc 0 r :=
    inter_subset_inter_right _ (Icc_subset_Icc le_rfl ha.2.2)
  have hr : S ∩ Icc d r ⊆ S ∩ Icc 0 r :=
    inter_subset_inter_right _ (Icc_subset_Icc hd.2.1 le_rfl)
  simp only [pairValue,segment_center he,
    segment_center (fun v hv => he v (hl hv)),segment_center (fun v hv => he v (hr hv)),
    he _ ha,he _ hd,sub_sub_sub_cancel_right]

theorem pairFloor.trace {q : ℝ} (hx : pairFloor S 0 r γ (linePath w) p q (linePath w p) (linePath w q))
    (hbc : b < c) (hout : ∀ v ∈ S ∩ Icc 0 r, v ≤ b ∨ c ≤ v) :
    pairFloor S 0 r γ (outsideTrace b c w) p q (linePath w p - linePath w 0)
      (linePath w q - linePath w 0) := by
  intro a ha d hd hap hqd
  rw [pairValue_trace hbc hout ha hd]
  exact hx a ha d hd hap hqd

theorem PairSlide.trace {q : ℝ}
    (hx : PairSlide S 0 r D γ (linePath w) p q (linePath w p) (linePath w q) a d s)
    (hbc : b < c) (hout : ∀ v ∈ S ∩ Icc 0 r, v ≤ b ∨ c ≤ v) :
    PairSlide S 0 r D γ (outsideTrace b c w) p q (linePath w p - linePath w 0)
      (linePath w q - linePath w 0) a d s := by
  refine ⟨hx.left,hx.right,hx.before,hx.order,hx.gap,hx.long,?_,?_⟩
  · rw [trace_center hbc hout w _ hx.right,sub_sub_sub_cancel_right]
    exact hx.slope
  · rw [pairValue_trace hbc hout hx.left hx.right]
    exact hx.cost

end OracleCount.GridCone
