module
public import GridCounts.StableReturnCount
public import GridCounts.StableSiteFiber
import Mathlib.Tactic

/-! # Width of the optimal path between returns

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
The split radius at a return is at most H. Since both distances to
the ends of its bin are at least s, each exterior gap is at most 2H/s.
Only the left gap at the first return and the right gap at the last
return contribute to the extra width.
-/

namespace OracleCount.GridCone

public theorem returnPair.width_le {S : Set ℝ} {r H s : ℝ} {x y : ℕ → ℝ}
    {j m a f c d : ℕ} {W : ℝ → ℝ}
    (hp : returnPair W H s x j y m a f c d) (hs : 0 < s) (_hx : Route S 0 r x j)
    (hb : BestPath S (fee W id 0) x j) (hy : Route S 0 r y m) :
    x (f+1)-x a ≤ y d-y c + 4*H/s := by
  obtain ⟨haf,hf,hcd,hd,hl,hr⟩ := hp
  have h₁ := (hb.split_exterior (haf.trans_lt hf) (hy.mem c (hcd.trans hd))
    (sub_pos.mp (hs.trans_le hl.1)) (sub_pos.mp (hs.trans_le hl.2.1))).trans hl.2.2
  have h₂ := (hb.split_exterior hf (hy.mem d hd)
    (sub_pos.mp (hs.trans_le hr.1)) (sub_pos.mp (hs.trans_le hr.2.1))).trans hr.2.2
  unfold splitRadius at h₁ h₂
  rw [← sub_le_iff_le_add',le_div_iff₀ hs]
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_left hl.2.1 (hs.le.trans hl.1),
    mul_le_mul_of_nonneg_right hr.1 (hs.le.trans hr.2.1)]

end OracleCount.GridCone
