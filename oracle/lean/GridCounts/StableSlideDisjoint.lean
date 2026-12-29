module
public import GridCounts.StableSlideCopy
import Mathlib.Tactic

/-! # Disjoint copies of near-tie events

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Two copies reaching the same sample would produce a cheaper insertion in the second copy. The improvement also forces every sufficiently good route to enter the interval.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {S T : Set ℝ} {r D γ η b c H z a d : ℝ} {v : (ℝ → ℝ) → ℤ} {I Q : Finset ℝ}

theorem slideCopy_disjoint (hD : 0 < D) (had : a < d) (hd : d-a ≤ D/4)
    (hγ : 32*γ < D^2*(d-a)) (hQ : ∀ p ∈ I, p+(d-a) ∈ Q) :
    Disjoint (slideCopy S r D γ a (z-a) v I Q) (slideCopy S r D γ d (z-d) v I Q) := by
  apply Set.disjoint_left.mpr
  rintro w ⟨⟨p,hp,j,k,s,h,hs⟩,_⟩ ⟨_,hF⟩
  let q := p+(d-a)
  have he : q-p = d-a := by unfold q; ring
  have hh : q-d = p-a := by unfold q; ring
  refine h.exclude (z := q) hD (by linarith only [he,had]) (he.trans_le hd)
    (by rwa [he]) (slideBand.cone hs (by linarith only [he,had]) ?_) (hF q (hQ p hp))
  unfold slideReadHeight
  rw [hh,he]
  ring

theorem slideCopy_hit (hf : (T ∩ Icc 0 r).Finite) (hbc : b < c+H)
    (hD : 0 < D) (haz : a < z) (hd : z-a ≤ D/4) (hγ : 16*(γ+η) < D^2*(z-a))
    (hi : ∀ p ∈ I, a ≤ p ∧ p ≤ a+H ∧ p+(z-a) ∈ T ∩ Icc 0 r) {w : Path × Path}
    (he : slideView b c H z w ∈ slideCopy (T \ Set.Ioo b (c+H)) r D γ a (z-a) v I Q) :
    slideHit T r b (c+H) η w := by
  obtain ⟨⟨p,hp,j,k,s,h,hs⟩,_⟩ := he
  obtain ⟨ha,hH,hp'⟩ := hi p hp
  let q := p+(z-a)
  have hq : q-p = z-a := by unfold q; ring
  have hq' : q-z = p-a := by unfold q; ring
  have h₀ : p < q := by linarith only [haz,hq]
  refine slideGain_hit hf hbc hp' ?_
  intro hF
  have hy : linePath w q-linePath w 0 =
      slideReadHeight D a (z-a) v p (slideView b c H z w) +
        (q-p)*slideDir D (v (outsideTrace b (c+H) w)) := by
    rw [← slidePiece_height w (by linarith only [hq',ha] : z ≤ q)
      (by linarith only [hq',hH] : q ≤ z+H)]
    simp only [slideReadHeight,slideView,hq,hq']
    ring
  have hm := (slideValue_move_gap (Y := linePath w q-linePath w 0) h.before h.gap h.long hD
    h.slope h₀ (hq.trans_le hd) (slideBand.cone hs h₀ hy)).trans h.cost
  have hl := hF j h.left k h.right (h.before.trans h₀)
    (show q < k by linarith only [h.long,hq,hd,hD])
  rw [hq] at hm
  change -η ≤ slideValue (T \ Set.Ioo b (c+H)) 0 r (outsideTrace b (c+H) w) j k q
    (linePath w q-linePath w 0) at hl
  change slideValue (T \ Set.Ioo b (c+H)) 0 r (outsideTrace b (c+H) w) j k q
    (linePath w q-linePath w 0) + D^2*(z-a)/16 ≤ γ at hm
  linarith only [hl,hm,hγ]

end OracleCount.GridCone
