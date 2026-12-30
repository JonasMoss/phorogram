module
public import GridCounts.StableTollFollowRate
public import GridCounts.StableTollGeometryStrip
import Mathlib.Tactic

/-! # Height exclusion up to the final signed bin

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Use the first outgoing reference edge to provide the missing
neighbour. The same extended path works for every earlier knot
in the first block and for every signed bin after the first one.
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

theorem Route.toll_follow_steps {i N : ℕ} {B : ℝ} (hx : Route S l r x j)
    (hs : (S ∩ Icc l r).Finite) (hj : (i+3)*K ≤ j)
    (hf : tollFollow (tollGain S l x F) K N i B) :
    ∃ c, (i+2)*K ≤ c ∧ c+K/N ≤ (i+3)*K ∧
      ∀ d, c ≤ d → d < c+K/N →
        tollGain S l x F (d+1) - tollGain S l x F d ≤ B/8 := by
  obtain ⟨c,hc,hc',h⟩ := hf
  refine ⟨c,hc,hc',?_⟩
  intro d hd hd'
  exact le_trans (sub_le_sub (hx.toll_gain_mono hs hd' (hc'.trans hj) F)
    (hx.toll_gain_mono hs hd (hd'.le.trans (hc'.trans hj)) F)) h

theorem Route.toll_barrier_span {i : ℕ} {H : ℝ} (hx : Route S l r x j)
    (hs : (S ∩ Icc l r).Finite) (ha : i*K ≤ a) (ha' : a ≤ tollBlock j K i)
    (hb : tollBlock j K (i+1) ≤ b) (hb' : b ≤ tollBlock j K (i+2))
    (hab : a < b) (hh : H < tollBarrier S l W x j K i v) :
    H < tollSpan S l {(x a+x b)/2} x j (fee W id v) (x a) (x b) := by
  have hbj : b ≤ j := hb'.trans (min_le_right ..)
  have haj := hab.le.trans hbj
  have hx' := hx.mono haj hbj hab
  apply (hx.tollSpan_gt_iff hs ⟨a,haj,rfl⟩ ⟨b,hbj,rfl⟩ hx'.le).mpr
  intro z _ hz h y m hy hc hret
  rcases h with rfl|h
  · rcases hret with h|⟨s,_,hs',h,_⟩
    · exact hx.toll_barrier_avoid hs ha ha' hb hb' hh hy hc h
    rcases h _ (mem_singleton_self _) with h|h <;> linarith
  rcases h _ (mem_singleton_self _) with h|h <;> linarith

theorem Route.toll_follow_step {i : ℕ} {H : ℝ} (hx : Route S l r x j)
    (hs : (S ∩ Icc l r).Finite)
    (hd : (i+2)*K ≤ d) (hd' : d+1 ≤ (i+3)*K) (hj : (i+3)*K ≤ j)
    (hH : 0 < H) (hv : -H ≤ v) (hv' : v ≤ H/2) (hh : H < tollBarrier S l W x j K i v)
    (hg : tollGain S l x (fee W id v) (d+1) - tollGain S l x (fee W id v) d ≤ H/4)
    (hy : Route S l (x d) y m) (oy : BestPath S (fee W id v) y m) :
    ∃ z, Route S l (x (d+1)) z (m+1) ∧ (∀ n ≤ m, z n = y n) ∧
      pathCost (fee W id v) z 0 (m+1) ≤ segmentValue S l (x (d+1)) (fee W id v) + H/4 ∧
      ∀ a, i*K ≤ a → a ≤ (i+1)*K → ∀ n, n+2 ≤ m → z (n+1) < x a → x a < z (n+2) →
        let A := z (n+1)-z n
        let B := z (n+2)-z (n+1)
        let C := z (n+3)-z (n+2)
        min (min (A*B) (B*C)) (H/(A+B+C)) <
          32*|W (x a) - splitChord W (x a) (z (n+1)) (z (n+2))| := by
  have hbj := hd'.trans hj
  have hsd := hs.subset (Set.inter_subset_inter_right _
    (Set.Icc_subset_Icc le_rfl (hx.site (show d ≤ j by omega)).2.2))
  have hopt := hy.optimum_cost hsd oy
  obtain ⟨z,hz,hzy,_,he⟩ := hx.toll_append hy d.le_succ hbj (fee W id v)
  rw [show d.succ - d = 1 by omega] at hz he
  have hc : pathCost (fee W id v) z 0 (m+1) ≤
      segmentValue S l (x (d+1)) (fee W id v) + H/4 := by
    unfold tollGain at hg
    linarith only [hg,hopt,he,pathCost_add (fee W id v) x (Nat.zero_le _) d.le_succ]
  refine ⟨z,hz,hzy,hc,?_⟩
  intro a ha ha' n hn hp hq
  have hab : a < d+1 :=
    Nat.lt_succ_of_le (ha'.trans ((Nat.mul_le_mul_right K (show i+1 ≤ i+2 by omega)).trans hd))
  have haj := hab.le.trans hbj
  have hspan := hx.toll_barrier_span hs ha (le_min ha' haj)
    ((min_le_left ..).trans (hd.trans d.le_succ)) (le_min hd' hbj) hab hh
  exact hx.tollSpan_strip hs ⟨a,haj,rfl⟩ ⟨d+1,hbj,rfl⟩ le_rfl le_rfl (.inl ⟨rfl,rfl⟩)
    hz hc (show n+3 ≤ m+1 by omega) hp hq hH hv hv' le_rfl hspan

end OracleCount.GridCone
