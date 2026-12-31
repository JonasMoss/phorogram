module
public import GridCounts.StableTollClip
import Mathlib.Tactic

/-! # Support inequalities between common knots

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Compare both signed subpaths with the same reference segment. Its
count cancels. No assumption on the price outside the segment is used.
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
variable {u h ε q L t : ℝ} {k K : ℕ} {p : Path × Path}

theorem Route.toll_segment_support (hx : Route S l r x j)
    (hs : (S ∩ Icc l r).Finite) (hy : Route S l r y m)
    (oy : BestPath S (fee W id v) y m)
    (hab : a ≤ b) (hb : b ≤ j) (hcd : c ≤ d) (hd : d ≤ m)
    (hl : y c = x a) (hr : y d = x b) :
    ((↑(b-a):ℝ) - ↑(d-c))*v ≤ tollLocal S W x a b (2*v) := by
  have hy' : Route S (x a) (x b) (fun n => y (c+n)) (d-c) :=
    (oy.restrict hcd hd).route hl (by simp [Nat.add_sub_of_le hcd,hr])
  have hf := hs.subset (Set.inter_subset_inter_right _ (Set.Icc_subset_Icc
    (hx.site (hab.trans hb)).2.1 (hx.site hb).2.2))
  have he := hy'.optimum_cost hf (oy.restrict hcd hd)
  have hshift (z : ℕ → ℝ) (i k : ℕ) (h : i ≤ k) (w : ℝ) :
      pathCost (fee W id w) (fun n => z (i+n)) 0 (k-i) = pathCost (fee W id w) z i k := by
    simpa only [zero_add,Nat.add_sub_of_le h] using pathCost_shift (fee W id w)
      (x:=fun n => z (i+n)) (y:=z) (a:=0) (b:=i) (m:=k-i) (fun n _ => by simp)
  have h₁ := hx.slide_segment_part hs hab hb (fun i _ hi => hx.mem _ (hi.trans hb)) (fee W id v)
  have h₂ := hy.slide_segment_part hs hcd hd (fun i _ hi => hy.mem _ (hi.trans hd)) (fee W id (2*v))
  rw [← he,← hshift x a b hab,fee_path_price,fee_path_price _ _ v (fun n => x (a+n))] at h₁
  rw [hl,hr,← hshift y c d hcd,fee_path_price] at h₂
  rw [tollLocal,← hshift x a b hab,fee_path_price]
  linarith only [h₁,h₂]

theorem Route.toll_segment_gap (hx : Route S l r x j)
    (hs : (S ∩ Icc l r).Finite) (hy : Route S l r y m) (hz : Route S l r z n)
    (oy : BestPath S (fee W id (-v)) y m) (oz : BestPath S (fee W id v) z n)
    (hab : a ≤ b) (hb : b ≤ j) (hcd : c ≤ d) (hd : d ≤ m)
    (hl : y c = x a) (hr : y d = x b)
    {f g : ℕ} (hfg : f ≤ g) (hg : g ≤ n) (hl' : z f = x a) (hr' : z g = x b) :
    v*((↑(d-c):ℝ) - ↑(g-f)) ≤ tollLocal S W x a b (-(2*v)) + tollLocal S W x a b (2*v) := by
  rw [← mul_neg]
  linarith only [hx.toll_segment_support hs hy oy hab hb hcd hd hl hr,
    hx.toll_segment_support hs hz oz hab hb hfg hg hl' hr']

end OracleCount.GridCone
