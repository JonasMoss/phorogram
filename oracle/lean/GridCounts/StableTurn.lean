module
public import GridCounts.StableTurnMeas
public import GridCounts.StableTurnCost
import Mathlib.Tactic

/-! # Forcing a disputed site

For oracle/notes/ratio-one-general.md §8, hypothesis (J).
A suitable shift makes the through route cheaper than every avoiding
route by more than the allowed excess. The site is then used by every
optimal route, and the shifted sample has no such dispute.
-/

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {S : Set ℝ} {l r p s R σ γ z : ℝ} {W V : ℝ → ℝ}

theorem turnNear.le {x y : ℕ → ℝ} {j m : ℕ}
    (hx : turnNear S l r γ W x j) (hs : (S ∩ Icc l r).Finite) (hy : Route S l r y m) :
    pathCost (fee W id 0) x 0 j ≤ pathCost (fee W id 0) y 0 m + γ := by
  exact hx.2.trans (add_le_add_left ((hy.minimum (P := fun _ _ => True) trivial hs
    (fee W id 0)).2 (mem_routeCosts.mpr ⟨y,m,hy,trivial,rfl⟩)) γ)

theorem disputedTurn_shift (hs : (S ∩ Icc l r).Finite) (hσ : |σ| = 1)
    (hg : 0 ≤ γ) (hsz : 0 < s) (hz : 0 < z) (hzR : z ≤ R)
    (hcost : 2*γ*s < z*R)
    (hV : ∀ a ∈ S ∩ Icc l r, V a = W a + if a=p then -(σ*z) else 0)
    (h : disputedTurn S l r p s R σ γ W) :
    splitUsed S l r p V ∧ ¬disputedTurn S l r p s R σ γ V := by
  obtain ⟨x,j,hx,i,hi,hp,hw,he⟩ := h.1
  have hd := hx.1.turn_cost_drop hi hp hw hσ hz hzR hV he
  have hdrop := ((lt_div_iff₀ hsz).mpr hcost).trans_le hd
  have hf {y m} (hy : Route S l r y m) (ha : ¬ UsesSite y m p) :
      pathCost (fee V id 0) x 0 j + γ < pathCost (fee V id 0) y 0 m := by
    rw [hy.turn_cost_same 0 m le_rfl (fun k _ hk h => ha ⟨k,hk,h⟩) hV]
    linarith only [hdrop,hx.le hs hy]
  constructor
  · intro y m hy hb
    by_contra ha
    have hm := hb.best x j (hx.1.left.trans hy.left.symm) (hx.1.right.trans hy.right.symm)
      hx.1.mem hx.1.inc
    linarith only [hm,hf hy ha,hg]
  · rintro ⟨_,y,m,hy,ha⟩
    exact (hf hy.1 ha).not_ge (hy.le hs hx.1)

end OracleCount.GridCone
