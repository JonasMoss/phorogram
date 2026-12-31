module
public import GridCounts.StableTollShortProb
public import GridCounts.StableTollReturn
import Mathlib.Tactic

/-! # A block cost that excludes all local returns

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
The savings on the middle block minus the local savings on three
blocks bound the cost of every return spanning the middle block.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {S : Set ℝ} {l r v γ s R : ℝ} {W : ℝ → ℝ} {F : ℝ → ℝ → ℝ}
    {x y : ℕ → ℝ} {j m a b c d : ℕ} {ι : Type} {I : Finset ι} {f g : ι → ℕ}
variable {K i : ℕ} {e : ℝ}

theorem Route.toll_local_mono (hx : Route S l r x j) (hs : (S ∩ Icc l r).Finite)
    (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b) (hb : b ≤ j) (W : ℝ → ℝ) (v : ℝ) :
    tollLocal S W x c d v ≤ tollLocal S W x a b v := by
  let F := fee W id v
  have hd := hdb.trans hb
  have hc := hcd.trans hd
  have ha := hac.trans hc
  have hf := hs.subset (Set.inter_subset_inter_right _ (Set.Icc_subset_Icc
    (hx.site ha).2.1 (hx.site hb).2.2))
  have h₁ := segmentValue_triangle hf (hx.mem _ ha) (hx.mem _ hb)
    ⟨hx.mem _ hc,hx.mono.monotoneOn ha hc hac,hx.mono.monotoneOn hc hb (hcd.trans hdb)⟩ F
  have hf' := hs.subset (Set.inter_subset_inter_right _ (Set.Icc_subset_Icc
    (hx.site hc).2.1 (hx.site hb).2.2))
  have h₂ := segmentValue_triangle hf' (hx.mem _ hc) (hx.mem _ hb)
    ⟨hx.mem _ hd,hx.mono.monotoneOn hc hd hcd,hx.mono.monotoneOn hd hb hdb⟩ F
  have h₃ := hx.slide_segment_part hs hac hc (fun n _ hn => hx.mem _ (hn.trans hc)) F
  have h₄ := hx.slide_segment_part hs hdb hb (fun n _ hn => hx.mem _ (hn.trans hb)) F
  unfold tollLocal
  linarith only [h₁,h₂,h₃,h₄,pathCost_add F x hac (hcd.trans hdb),pathCost_add F x hcd hdb]

/-- Use blocks of K bins. Block i is preceded by a full block and may
itself be truncated at the right endpoint. -/
def tollBlock (j K i : ℕ) := min ((i+1)*K) j

def tollBarrier (S : Set ℝ) (l : ℝ) (W : ℝ → ℝ) (x : ℕ → ℝ) (j K i : ℕ) (v : ℝ) :=
  let G := tollGain S l x (fee W id v)
  G (tollBlock j K (i+1)) - G (tollBlock j K i) -
    tollLocal S W x (i*K) (tollBlock j K (i+2)) v

theorem Route.toll_barrier_le (hx : Route S l r x j) (hs : (S ∩ Icc l r).Finite)
    (ha : i*K ≤ a) (ha' : a ≤ tollBlock j K i)
    (hb : tollBlock j K (i+1) ≤ b) (hb' : b ≤ tollBlock j K (i+2)) (W : ℝ → ℝ) (v : ℝ) :
    tollBarrier S l W x j K i v ≤ pinToll S l (x a) (x b) (fee W id v) := by
  let F := fee W id v
  have hm : tollBlock j K i ≤ tollBlock j K (i+1) := by unfold tollBlock; gcongr; omega
  have hab := ha'.trans (hm.trans hb)
  have hbj := hb'.trans (min_le_right ..)
  have h₁ := hx.toll_gain_mono hs ha' (min_le_right ..) F
  have h₂ := hx.toll_gain_mono hs hb hbj F
  have h₃ := hx.toll_local_mono hs ha hab hb' (min_le_right ..) W v
  unfold tollBarrier
  dsimp only
  unfold tollGain tollLocal pinToll at *
  linarith only [h₁,h₂,h₃,pathCost_add F x (Nat.zero_le a) hab]

theorem Route.toll_barrier_avoid (hx : Route S l r x j) (hs : (S ∩ Icc l r).Finite)
    (ha : i*K ≤ a) (ha' : a ≤ tollBlock j K i)
    (hb : tollBlock j K (i+1) ≤ b) (hb' : b ≤ tollBlock j K (i+2))
    (hh : γ < tollBarrier S l W x j K i v)
    (hy : Route S l (x b) y m)
    (hc : pathCost (fee W id v) y 0 m ≤ segmentValue S l (x b) (fee W id v) + γ) :
    ¬ UsesSite y m (x a) := by
  intro hya
  have hm : tollBlock j K i ≤ tollBlock j K (i+1) := by unfold tollBlock; gcongr; omega
  have hab := ha'.trans (hm.trans hb)
  have hbj := hb'.trans (min_le_right ..)
  have haj := hab.trans hbj
  have hp := (hx.pinToll_min hs ⟨a,haj,rfl⟩ ⟨b,hbj,rfl⟩
    (hx.mono.monotoneOn haj hbj hab) (fee W id v)).2 (mem_routeCosts.mpr ⟨y,m,hy,hya,rfl⟩)
  exact (hh.trans_le (hx.toll_barrier_le hs ha ha' hb hb' W v)).not_ge
    (le_of_add_le_add_left (hp.trans hc))

end OracleCount.GridCone
