module
public import GridCounts.StableTollMissing
import Mathlib.Tactic

/-! # Local price savings and doubled-price savings

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
If the doubled-price savings are small, the signed optimizer is close
at zero. Count its possible changes on the substituted interval.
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

/-- Savings from optimizing a single stretch, keeping both ends. -/
def tollLocal (S : Set ℝ) (W : ℝ → ℝ) (x : ℕ → ℝ) (a b : ℕ) (v : ℝ) :=
  pathCost (fee W id v) x a b - segmentValue S (x a) (x b) (fee W id v)

theorem Route.toll_local_le (hx : Route S l r x j)
    (hs : (S ∩ Icc l r).Finite) (hab : a ≤ b) (hb : b ≤ j) (W : ℝ → ℝ) (v : ℝ) :
    tollLocal S W x a b v ≤ tollGain S l x (fee W id v) b - tollGain S l x (fee W id v) a := by
  have hf := hs.subset (Set.inter_subset_inter_right _ (Set.Icc_subset_Icc
    (le_refl l) (hx.site hb).2.2))
  have h := segmentValue_triangle hf (hx.left ▸ hx.mem 0 (Nat.zero_le _)) (hx.mem _ hb)
    ⟨hx.mem _ (hab.trans hb),(hx.site (hab.trans hb)).2.1,hx.mono.monotoneOn (hab.trans hb) hb hab⟩
    (fee W id v)
  unfold tollGain tollLocal
  rw [← pathCost_add _ x (Nat.zero_le a) hab]
  linarith only [h]

theorem visitTurnCover.toll_local (hc : visitTurnCover S l r 0 s R γ W N)
    (hs : (S ∩ Icc l r).Finite) (hg : 0 ≤ γ)
    (hx : Route S l r x j) (ox : BestPath S (fee W id 0) x j)
    (hab : a ≤ b) (hb : b ≤ j) (hcd : c ≤ d) (hd : d ≤ m)
    (hl : y c = x a) (hr : y d = x b)
    (ho : BestPath S (fee W id v) (fun i => y (c+i)) (d-c))
    (hh : tollLocal S W x a b (2*v) ≤ γ) :
    let A := N ∪ visitFaultTimes W s R x j ∪ visitFaultTimes W s R y m
    tollLocal S W x a b v ≤ ((visitInside A (x a) (x b)).card:ℝ) * |v| := by
  intro A
  let X := fun i => x (a+i)
  let Y := fun i => y (c+i)
  have hx' : Route S (x a) (x b) X (b-a) :=
    (ox.restrict hab hb).route rfl (by simp [Nat.add_sub_of_le hab])
  have hy' : Route S (x a) (x b) Y (d-c) :=
    ho.route hl (by simp [Nat.add_sub_of_le hcd,hr])
  have hf := hs.subset (Set.inter_subset_inter_right _ (Set.Icc_subset_Icc
    (hx.site (hab.trans hb)).2.1 (hx.site hb).2.2))
  have hlower (p : ℝ) : pathCost (fee W id p) X 0 (b-a) -
      pathCost (fee W id p) Y 0 (d-c) ≤ tollLocal S W x a b p := by
    have he := pathCost_shift (fee W id p) (x:=X) (y:=x) (a:=0) (b:=a) (m:=b-a)
      (fun i _ => by simp [X])
    rw [zero_add,Nat.add_sub_of_le hab] at he
    rw [he,tollLocal]
    exact sub_le_sub_left ((hy'.minimum (P:=fun _ _ => True) trivial hf _).2
      (mem_routeCosts.mpr ⟨Y,d-c,hy',trivial,rfl⟩)) _
  have hi := (hlower (2*v)).trans hh
  have hv := ho.best X (b-a) (hx'.left.trans hy'.left.symm)
    (hx'.right.trans hy'.right.symm) hx'.mem hx'.inc
  have h₀ := (ox.restrict hab hb).best Y (d-c) (hy'.left.trans hx'.left.symm)
    (hy'.right.trans hx'.right.symm) hy'.mem hy'.inc
  change pathCost (fee W id 0) X 0 (b-a) ≤ pathCost (fee W id 0) Y 0 (d-c) at h₀
  change pathCost (fee W id v) Y 0 (d-c) ≤ pathCost (fee W id v) X 0 (b-a) at hv
  rw [fee_path_price,fee_path_price _ _ (2*v) Y] at hi
  rw [fee_path_price,fee_path_price _ _ v X] at hv
  have he (p : ℝ) : pathCost (fee W id p) X 0 (b-a) = pathCost (fee W id p) x a b := by
    simpa only [zero_add,Nat.add_sub_of_le hab] using
      pathCost_shift (fee W id p) (x:=X) (y:=x) (a:=0) (b:=a) (m:=b-a) (fun i _ => by simp [X])
  have hdrop : pathCost (fee W id 0) Y 0 (d-c) ≤ pathCost (fee W id 0) x a b + γ := by
    rw [← he 0]
    linarith only [hi,hv]
  have hcount := hc.toll_count hs hg hx ox hab hb hcd hd hy' hdrop
  have hmul := (le_abs_self ((↑(b-a)-↑(d-c):ℝ)*v)).trans
    ((abs_mul _ _).le.trans (mul_le_mul_of_nonneg_right hcount (abs_nonneg v)))
  rw [tollLocal,← he v,← hy'.optimum_cost hf ho,fee_path_price,fee_path_price _ _ v Y]
  unfold A
  linarith only [h₀,hmul]

end OracleCount.GridCone
