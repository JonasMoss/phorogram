module
public import GridCounts.StableSlideSite
import Mathlib.Tactic

/-! # Sliding the endpoints of a group of knots

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Keep the first and last knots of a group. After moving them together the fee of their connecting chord is unchanged. This includes groups of one knot.
-/

open Real Set MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

def pairValue (S : Set ℝ) (l r : ℝ) (W : ℝ → ℝ) (a b p q y z : ℝ) :=
  let F := fee W id 0
  segmentValue S l a F + slideFee (p-a) (y-W a) + slideFee (q-p) (z-y) +
    slideFee (b-q) (W b-z) + segmentValue S b r F - segmentValue S l r F

def pairFloor (S : Set ℝ) (l r γ : ℝ) (W : ℝ → ℝ) (p q y z : ℝ) : Prop :=
  ∀ a ∈ S ∩ Icc l r, ∀ b ∈ S ∩ Icc l r, a < p → q < b →
    -γ ≤ pairValue S l r W a b p q y z

structure PairSlide (S : Set ℝ) (l r D γ : ℝ) (W : ℝ → ℝ) (p q y z a b s : ℝ) : Prop where
  left : a ∈ S ∩ Icc l r
  right : b ∈ S ∩ Icc l r
  before : a < p
  order : p ≤ q
  gap : p-a + 3*D/4 ≤ b-q
  long : D ≤ b-q
  slope : W b-z = (b-q)*s
  cost : pairValue S l r W a b p q y z ≤ γ

end OracleCount.GridCone
