module
public import GridCounts.StableAnchorForceLong
import Mathlib.Tactic

/-! # Forcing a disputed knot with a large change of slope

For oracle/notes/ratio-one-general.md §8, zero-price stability.
The mesh is needed only on the two incident bins of the test
route before the shift. Every optimum after the shift includes
the site and has a long bin next to it.
-/

open Set MeasureTheory
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone


variable {S : Set ℝ} {l r p u T σ γ z : ℝ} {W V : ℝ → ℝ}

theorem anchor_shift_local {x : ℕ → ℝ} {j i : ℕ}
    (hs : (S ∩ Icc l r).Finite) (hσ : |σ| = 1) (hg : 0 ≤ γ) (hT : 0 < T)
    (hu : 0 < u) (hz : 0 < z) (hzT : z ≤ T*u/4) (hcost : 4*γ < T*z)
    (hV : ∀ a ∈ S ∩ Icc l r, V a = W a + if a=p then σ*z else 0)
    (hx : turnNear S l r γ W x j) (hi : i+2 ≤ j) (hp : x (i+1) = p)
    (ha : u ≤ x (i+1) - x i) (hb : u ≤ x (i+2) - x (i+1))
    (ht : T ≤ σ * edgeTurn W (x i) (x (i+1)) (x (i+2))) :
    anchorUsed S l r p T V ∧ ¬ anchorDispute S l r p T σ γ V := by
  have hd := hx.1.anchor_cost_drop hi hp hσ hu hz hzT ha hb hV ht
  have hdrop : pathCost (fee V id 0) x 0 j + T*z ≤ segmentValue S l r (fee W id 0) := by
    unfold segmentValue
    linarith only [hd,hcost,hx.2,hg]
  have he : ∀ a ∈ S ∩ Icc l r, V a = W a + if a=p then -(-σ*z) else 0 := by
    simpa only [neg_mul,neg_neg] using hV
  have hf {y m} (hy : Route S l r y m) (ha : ¬ UsesSite y m p) :
      pathCost (fee V id 0) x 0 j + γ < pathCost (fee V id 0) y 0 m := by
    rw [hy.turn_cost_same 0 m le_rfl (fun k _ hk h => ha ⟨k,hk,h⟩) he]
    linarith only [hd,hcost,hg,hx.le hs hy]
  constructor
  · intro y m hy hbest
    have hm := hbest.best x j (hx.1.left.trans hy.left.symm) (hx.1.right.trans hy.right.symm)
      hx.1.mem hx.1.inc
    have huse : UsesSite y m p := by
      by_contra hn
      linarith only [hm,hf hy hn,hg]
    have hl : l < p := by
      rw [← hx.1.left,← hp]
      exact hx.1.mono (Nat.zero_le j) (show i+1 ≤ j by omega) (by omega)
    have hr : p < r := by
      rw [← hx.1.right,← hp]
      exact hx.1.mono (show i+1 ≤ j by omega) (le_refl j) hi
    obtain ⟨_|k,hk,hp'⟩ := huse
    · exact (hl.ne (hy.left.symm.trans hp')).elim
    have hk' : k+2 ≤ m := lt_of_le_of_ne hk (fun e => by
      rw [e,hy.right] at hp'
      exact hr.ne hp'.symm)
    exact ⟨k,hk',hp',hy.anchor_long_of_drop hs hk' hp' hσ hT hz hV
      ((add_le_add_left hm _).trans hdrop)⟩
  · rintro ⟨_,y,m,hy,ha'⟩
    exact (hf hy.1 ha').not_ge (hy.le hs hx.1)

theorem anchor_shift (hs : (S ∩ Icc l r).Finite) (hσ : |σ| = 1)
    (hg : 0 ≤ γ) (hT : 0 < T) (hu : 0 < u)
    (hsep : ∀ a ∈ S, ∀ b ∈ S, a < b → u ≤ b-a)
    (hz : 0 < z) (hzT : z ≤ T*u/4) (hcost : 4*γ < T*z)
    (hV : ∀ a ∈ S ∩ Icc l r, V a = W a + if a=p then σ*z else 0)
    (h : anchorDispute S l r p T σ γ W) :
    anchorUsed S l r p T V ∧ ¬ anchorDispute S l r p T σ γ V := by
  obtain ⟨x,j,hx,i,hi,hp,ht⟩ := h.1
  have hi' : i < j := by omega
  exact anchor_shift_local hs hσ hg hT hu hz hzT hcost hV hx hi hp
    (hsep _ (hx.1.mem _ hi'.le) _ (hx.1.mem _ hi') (hx.1.inc i hi'))
    (hsep _ (hx.1.mem _ hi') _ (hx.1.mem _ hi) (hx.1.inc (i+1) hi)) ht

end OracleCount.GridCone
