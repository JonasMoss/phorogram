module
public import Penalised.FastFlankSplit
import Mathlib.Tactic

/-! Global count stability under a change in one interval. The exterior paths can differ by separate additive constants. See oracle/notes/response-tubes.md, Total count comparison. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.FlankTotal
open Real Set PressureGrid PressureGaussian SurvivalMenu SurvivalWindow SurvivalConfidence LongResponse.Interlace RigidityHeight RigidityWinner FlankLocal FlankCount
open scoped Classical

variable {m : ℕ} {G : Grid m} {z w : Vec m} {l r p : ℝ}

def cost (p : ℝ) := 12 + 14000000*log p

structure Window (G : Grid m) (p l r : ℝ) : Prop where
  lo : 0 ≤ l
  order : l ≤ r
  hi : r ≤ m*G.step
  room : r-l+4 ≤ 2*(RigidityScale.length p:ℝ)

structure Exterior (G : Grid m) (z w : Vec m) (l r : ℝ) : Prop where
  left : Same (path G z) (path G w) 0 l
  right : Same (path G z) (path G w) r (m*G.step)

theorem Exterior.symm (h : Exterior G z w l r) : Exterior G w z l r :=
  ⟨h.left.symm,h.right.symm⟩

theorem upper (hg : Full G) (ha : Qualified G z p) (hb : Qualified G w p)
    (hw : Window G p l r) (hs : Exterior G z w l r) :
    ((select G w).card:ℝ) - (select G z).card ≤ cost p := by
  have hz := FlankLocal.valid hg z
  obtain ⟨a,u,ha₀,hal,hlu,_,hua,hka,_⟩ :=
    FlankSplit.bracket hz hw.lo (hw.order.trans hw.hi)
  obtain ⟨v,b,_,hvr,hrb,hbH,hbv,_,hkb⟩ :=
    FlankSplit.bracket hz (hw.lo.trans hw.order) hw.hi
  have hab := hal.trans (hw.order.trans hrb)
  have hroom : b-a ≤ 2*(RigidityScale.length p:ℝ) := by linarith [hw.room]
  have hleft := FlankSide.left hg ha.widths hb (hs.left.restrict le_rfl hal) hka
  have hright := FlankSide.right hg ha.widths hb (hs.right.restrict hrb le_rfl) hkb
  have hsum : (select G w).card + (insideBins (select G z) a b).card ≤
      (select G z).card + (insideBins (select G w) a b).card + 4 := by
    have h₁ := (FlankSplit.total hz ha₀ hab hbH).1
    have h₂ := (FlankSplit.total (FlankLocal.valid hg w) ha₀ hab hbH).2
    omega
  have ht' : ((select G w).card:ℝ) + (insideBins (select G z) a b).card ≤
      (select G z).card + ((insideBins (select G w) a b).card:ℝ) + 4 := by exact_mod_cast hsum
  unfold cost
  linarith only [ht',(abs_le.mp (ha.count a b ha₀ hab hbH hroom)).2,
    (abs_le.mp (hb.count a b ha₀ hab hbH hroom)).1]

theorem count (hg : Full G) (ha : Qualified G z p) (hb : Qualified G w p)
    (hw : Window G p l r) (hs : Exterior G z w l r) :
    |((select G z).card:ℝ) - (select G w).card| ≤ cost p :=
  abs_sub_le_iff.mpr ⟨upper hg hb ha hw hs.symm,upper hg ha hb hw hs⟩

theorem rate (hg : Full G) (ha : Qualified G z p) (hb : Qualified G w p)
    (hw : Window G p l r) (hs : Exterior G z w l r) :
    |PressureGrid.rate G z - PressureGrid.rate G w| ≤ cost p / (m*G.step) := by
  have hh := mul_pos (Nat.cast_pos.mpr G.size) G.pos
  rw [PressureGrid.rate,PressureGrid.rate,← sub_div,abs_div,abs_of_pos hh]
  exact div_le_div_of_nonneg_right (count hg ha hb hw hs) hh.le

end OracleCount.Penalised.Extreme.Fast.FlankTotal
