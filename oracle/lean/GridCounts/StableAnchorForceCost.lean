module
public import GridCounts.StableAnchorDef
import Mathlib.Tactic

/-! # Change of cost at one large turn

For oracle/notes/ratio-one-general.md §8, zero-price stability.
The exact cost difference is linear in the change of slope,
with a quadratic correction involving the incident widths.
-/

open Set MeasureTheory
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone


variable {S : Set ℝ} {l r a b p T u σ z : ℝ} {W V : ℝ → ℝ}
  {x : ℕ → ℝ} {i j : ℕ}

private theorem anchor_edge_difference (hl : a < p) (hr : p < b)
    (hσ : |σ| = 1) (ha : V a = W a) (hb : V b = W b) (hp : V p = W p + σ*z) :
    (fee W id 0 a p + fee W id 0 p b) - (fee V id 0 a p + fee V id 0 p b) =
      2*(σ*edgeTurn W a p b)*z - (1/(p-a)+1/(b-p))*z^2 := by
  have hsq : σ^2 = 1 := by rw [← sq_abs,hσ,one_pow]
  have hd := sub_pos.mpr hl
  have hd' := sub_pos.mpr hr
  simp only [fee,energy,edgeTurn,edgeSlope,ha,hb,hp]
  field_simp
  ring_nf
  simp only [hsq,mul_one]

theorem Route.anchor_cost_difference (hx : Route S l r x j) (hi : i+2 ≤ j) (hp : x (i+1) = p)
    (hσ : |σ| = 1)
    (hV : ∀ a ∈ S ∩ Icc l r, V a = W a + if a=p then σ*z else 0) :
    pathCost (fee W id 0) x 0 j - pathCost (fee V id 0) x 0 j =
      2*(σ*edgeTurn W (x i) p (x (i+2)))*z - (1/(p-x i)+1/(x (i+2)-p))*z^2 := by
  have hi' : i < j := by omega
  have hl : x i < p := (hx.inc i hi').trans_eq hp
  have hr : p < x (i+2) := hp.symm.trans_lt (hx.inc (i+1) hi)
  have ha : V (x i) = W (x i) := by rw [hV _ (hx.site hi'.le),ite_eq_right hl.ne,add_zero]
  have hb : V (x (i+2)) = W (x (i+2)) := by rw [hV _ (hx.site hi),ite_eq_right hr.ne',add_zero]
  have hp' : V p = W p + σ*z := by rw [hV _ (hp ▸ hx.site hi'),ite_eq_left rfl]
  have hf (Y : ℝ → ℝ) : pathCost (fee Y id 0) x 0 j =
      pathCost (fee Y id 0) x 0 i + fee Y id 0 (x i) p + fee Y id 0 p (x (i+2)) +
      pathCost (fee Y id 0) x (i+2) j := by
    rw [← pathCost_add _ _ (Nat.zero_le (i+2)) hi,
      ← pathCost_add _ _ (Nat.zero_le (i+1)) (Nat.le_succ _),pathCost_single,
      ← pathCost_add _ _ (Nat.zero_le i) (Nat.le_succ _),pathCost_single,hp]
  have hleft : ∀ k, 0 ≤ k → k ≤ i → x k ≠ p := fun k _ hk =>
    ((hx.mono.monotoneOn (show k ≤ j by omega) hi'.le hk).trans_lt hl).ne
  have hright : ∀ k, i+2 ≤ k → k ≤ j → x k ≠ p := fun k hk hj =>
    (hr.trans_le (hx.mono.monotoneOn hi hj hk)).ne'
  have he : ∀ a ∈ S ∩ Icc l r, V a = W a + if a=p then -(-σ*z) else 0 := by
    simpa only [neg_mul,neg_neg] using hV
  rw [hf W,hf V,hx.turn_cost_same 0 i hi'.le hleft he,
    hx.turn_cost_same (i+2) j le_rfl hright he]
  linarith only [anchor_edge_difference hl hr hσ ha hb hp']

theorem Route.anchor_cost_drop (hx : Route S l r x j) (hi : i+2 ≤ j) (hp : x (i+1) = p)
    (hσ : |σ| = 1) (hu : 0 < u) (hz : 0 < z) (hzT : z ≤ T*u/4)
    (ha : u ≤ x (i+1) - x i) (hb : u ≤ x (i+2) - x (i+1))
    (hV : ∀ a ∈ S ∩ Icc l r, V a = W a + if a=p then σ*z else 0)
    (ht : T ≤ σ * edgeTurn W (x i) (x (i+1)) (x (i+2))) :
    3*T*z/2 ≤ pathCost (fee W id 0) x 0 j - pathCost (fee V id 0) x 0 j := by
  rw [hx.anchor_cost_difference hi hp hσ hV,← hp]
  have h := add_le_add (one_div_le_one_div_of_le hu ha) (one_div_le_one_div_of_le hu hb)
  have hq : (1/u+1/u)*z^2 ≤ T*z/2 := by
    field_simp
    linarith
  linarith only [(mul_le_mul_of_nonneg_right h (sq_nonneg z)).trans hq,
    mul_le_mul_of_nonneg_right ht hz.le]

end OracleCount.GridCone
