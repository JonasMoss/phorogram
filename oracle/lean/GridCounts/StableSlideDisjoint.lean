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
  rintro w ⟨⟨p,hp,q,hq,j,k,s,h,hs⟩,_⟩ ⟨_,hF⟩
  have he (x : ℝ) : slideReadHeight D d (z-d) v (x+(d-a)) w =
      slideReadHeight D a (z-a) v x w + (d-a)*slideDir D (v w.2.1) := by
    unfold slideReadHeight
    rw [show x+(d-a)-d = x-a by ring]
    ring
  exact h.exclude hs hD (sub_pos.mpr had) hd (by linarith only [hγ]) (he p) (he q)
    (hF _ (hQ p hp) _ (hQ q hq) (add_le_add_left h.order _))

theorem slideCopy_hit (hf : (T ∩ Icc 0 r).Finite) (hbc : b < c+H)
    (hD : 0 < D) (haz : a < z) (hd : z-a ≤ D/4) (hγ : 16*(γ+η) < D^2*(z-a))
    (hi : ∀ p ∈ I, a ≤ p ∧ p ≤ a+H ∧ p+(z-a) ∈ T ∩ Icc 0 r) {w : Path × Path}
    (he : slideView b c H z w ∈ slideCopy (T \ Set.Ioo b (c+H)) r D γ a (z-a) v I Q) :
    slideHit T r b (c+H) η w := by
  obtain ⟨⟨p,hp,q,hq,j,k,s,h,hs⟩,_⟩ := he
  have he (x : ℝ) (hx : x ∈ I) : linePath w (x+(z-a))-linePath w 0 =
      slideReadHeight D a (z-a) v x (slideView b c H z w) +
        (z-a)*slideDir D (v (outsideTrace b (c+H) w)) := by
    obtain ⟨hl,hr,_⟩ := hi x hx
    rw [← slidePiece_height w (by linarith only [hl] : z ≤ x+(z-a))
      (by linarith only [hr] : x+(z-a) ≤ z+H)]
    simp only [slideReadHeight,slideView,show x+(z-a)-z = x-a by ring]
    ring
  intro y m hy
  by_contra hmiss
  have hys : Route (T \ Set.Ioo b (c+H)) 0 r y m := by
    refine ⟨hy.1.left,hy.1.right,?_,hy.1.inc⟩
    exact fun i hi => ⟨hy.1.mem i hi,fun hm => hmiss ⟨i,hi,hm⟩⟩
  have hF := hy.pair_floor hf Set.sdiff_subset hys (hi _ hp).2.2 (hi _ hq).2.2
    (add_le_add_left h.order _)
  apply h.exclude hs hD (sub_pos.mpr haz) hd hγ (he p hp) (he q hq)
  refine hF.trace hbc fun v hv => ?_
  exact or_iff_not_imp_left.mpr fun hl => le_of_not_gt fun hr => hv.1.2 ⟨not_le.mp hl,hr⟩

end OracleCount.GridCone
