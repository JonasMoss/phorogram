module
public import GridCounts.StableCrossExchange
public import GridCounts.StableSiteFiber
import Mathlib.Tactic

/-! # Splitting an edge of a signed optimum after an affine change

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
The two slopes change by the same amount. The gain from insertion
therefore stays bounded by the signed price on the original sample.
-/

noncomputable section
@[expose] public section
namespace OracleCount.GridCone

theorem BestPath.visit_split {S : Set ℝ} {W V : ℝ → ℝ} {p b e f : ℝ}
    {x : ℕ → ℝ} {j i : ℕ} (hx : BestPath S (fee W id p) x j)
    (hi : i < j) (hb : b ∈ S) (hl : x i < b) (hr : b < x (i+1))
    (he : V (x i) = W (x i) - (e + f*x i)) (hf : V b = W b - (e + f*b))
    (hg : V (x (i+1)) = W (x (i+1)) - (e + f*x (i+1))) :
    splitGain (b-x i) (x (i+1)-b) |edgeTurn V (x i) b (x (i+1))| ≤ p := by
  have ht : edgeTurn V (x i) b (x (i+1)) = edgeTurn W (x i) b (x (i+1)) := by
    unfold edgeTurn edgeSlope
    rw [he,hf,hg]
    have ha := sub_pos.mpr hl
    have hc := sub_pos.mpr hr
    field_simp
    ring
  have h := hx.two (Nat.lt_succ_self i) hi hb hl hr
  rw [pathCost_single] at h
  rw [ht,← fee_splitGain W hl hr]
  unfold fee at h ⊢
  linarith only [h]

end OracleCount.GridCone
