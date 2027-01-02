module
public import GridCounts.StableTollBend
import Mathlib.Tactic

/-! # A local second price difference controls each splice

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
No cost from outside the segment enters the comparison.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {S : Set ℝ} {l r v γ s R : ℝ} {W : ℝ → ℝ} {F : ℝ → ℝ → ℝ}
    {x y z : ℕ → ℝ} {j m n a b c d : ℕ} {N : Finset ℝ}
variable {H : ℝ} {K i : ℕ}

def tollLocalBend (S : Set ℝ) (W : ℝ → ℝ) (x : ℕ → ℝ) (a b : ℕ) (v : ℝ) :=
  tollLocal S W x a b (2*v) - 2*tollLocal S W x a b v

theorem Route.toll_local_bend (hx : Route S 0 r x j) (hs : (S ∩ Icc 0 r).Finite)
    (hab : a ≤ b) (hb : b ≤ j) (hy : Route S (x a) (x b) y m)
    (oy : pathCost (fee W id v) y 0 m ≤ segmentValue S (x a) (x b) (fee W id v) + H) :
    pathCost (fee W id 0) y 0 m - pathCost (fee W id 0) x a b ≤
      tollLocalBend S W x a b v + 2*H := by
  have hf := hs.subset (Set.inter_subset_inter_right _ (Set.Icc_subset_Icc
    (hx.site (hab.trans hb)).2.1 (hx.site hb).2.2))
  have hv := (hy.minimum (P:=fun _ _ => True) trivial hf (fee W id (2*v))).2
    (mem_routeCosts.mpr ⟨y,m,hy,trivial,rfl⟩)
  change segmentValue S (x a) (x b) _ ≤ pathCost _ y 0 m at hv
  have hshift (w : ℝ) :
      pathCost (fee W id w) x a b = pathCost (fee W id 0) x a b + ↑(b-a)*w := by
    simp only [pathCost,fee,add_zero,sum_add_distrib,sum_const,Nat.card_Ico,nsmul_eq_mul]
  rw [fee_path_price] at hv oy
  unfold tollLocalBend tollLocal
  rw [hshift (2*v),hshift v]
  linarith only [hv,oy]

theorem Route.toll_local_bend_nonneg (hx : Route S 0 r x j) (hs : (S ∩ Icc 0 r).Finite)
    (ox : BestPath S (fee W id 0) x j) (hab : a < b) (hb : b ≤ j) (v : ℝ) :
    0 ≤ tollLocalBend S W x a b v := by
  have ha := hab.le.trans hb
  have hf := hs.subset (Set.inter_subset_inter_right _ (Set.Icc_subset_Icc
    (hx.site ha).2.1 (hx.site hb).2.2))
  obtain ⟨y,m,hl,hr,oy⟩ := finite_best_path (fee W id v)
    (hx.mem _ ha) (hx.mem _ hb) (hx.mono ha hb hab) hf
  have hy := oy.route hl hr
  have he := hx.toll_local_bend hs hab.le hb hy (H:=0)
    (by rw [hy.optimum_cost hf oy,add_zero] : pathCost (fee W id v) y 0 m ≤
      segmentValue S (x a) (x b) (fee W id v) + 0)
  simpa only [mul_zero,add_zero] using
    (sub_nonneg.mpr (ox.segment hab.le hb y m hl hr oy.mem oy.inc)).trans
      he

/-- Even a signed competitor with a small excess can be inserted into the
zero-price path. Twice that excess is added to the local second difference. -/
theorem Route.toll_local_near (hx : Route S 0 r x j) (hs : (S ∩ Icc 0 r).Finite)
    (ox : BestPath S (fee W id 0) x j) (hab : a ≤ b) (hb : b ≤ j)
    (hy : Route S (x a) (x b) y m)
    (oy : pathCost (fee W id v) y 0 m ≤ segmentValue S (x a) (x b) (fee W id v) + H)
    (he : tollLocalBend S W x a b v + 2*H ≤ γ) :
    ∃ z, turnNear S 0 r γ W z (a+m+(j-b)) ∧ ∀ d ≤ m, z (a+d) = y d := by
  obtain ⟨z,hl,hr,hm,hi,_,hz,_,hc⟩ := ox.splice_path hab hb y m hy.left hy.right hy.mem hy.inc
  refine ⟨z,⟨⟨hl.trans hx.left,hr.trans hx.right,hm,hi⟩,?_⟩,hz⟩
  change _ ≤ segmentValue S 0 r (fee W id 0) + γ
  rw [hc,← hx.optimum_cost hs ox,← pathCost_add _ _ (Nat.zero_le b) hb,
    ← pathCost_add _ _ (Nat.zero_le a) hab]
  linarith only [hx.toll_local_bend hs hab hb hy oy,he]

end OracleCount.GridCone
