module
public import GridCounts.StableTollCoreBound
import Mathlib.Tactic

/-! # Weighted cut test on full intervals

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Only actual intervals of the route are tested. Decreasing the outer cutoff
or increasing the inner cutoff can only decrease the cost.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {S : Set ℝ} {r v P d e D M B : ℝ} {W : ℝ → ℝ}
    {x : ℕ → ℝ} {j m a b i k K N : ℕ} {I J : Finset ℕ}
variable {F : ℕ → ℕ → ℝ} {U : ℕ → ℝ} {L n : ℕ}
variable {R u t h ε q ρ η μ c L : ℝ}

def tollPairCore (S : Set ℝ) (W : ℝ → ℝ) (x : ℕ → ℝ) (j K N : ℕ) (v : ℝ) :=
  tollCoreBand j (tollData S W x (-v)) K N + tollCoreBand j (tollData S W x v) K N

def tollCoreSuccess (n : ℕ) (u h c η ε : ℝ) (p : Path × Path) : Prop :=
  let S := latticeSites 0 u
  let L := (n:ℝ)*u
  let t := (1/u)^((1:ℝ)/5)
  let K := ⌈c/h⌉₊
  let N := ⌈η*t⌉₊
  ∃ x j, Route S 0 (u*n) x j ∧ BestPath S (fee (linePath p) id 0) x j ∧
    tollPairCore S (linePath p) x j K N (linePrice u h) ≤ h*ε*L*u

/-- The price limit is outside the mesh limit. The two cutoff constants
are chosen before either limit. A single sequence of window sizes suffices. -/
def StableTollCore : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ q > (0:ℝ), ∃ᶠ m : ℕ in atTop, ∀ c > (0:ℝ), ∃ η > (0:ℝ),
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ),
      lineLaw.real {p | ¬ tollCoreSuccess (m*⌈(m:ℝ)/u⌉₊) u h c η ε p} ≤ 1-q

theorem Route.toll_pair_core (hx : Route S 0 r x j) (hs : (S ∩ Icc 0 r).Finite)
    (W : ℝ → ℝ) (v : ℝ) (K N : ℕ) :
    tollPairCore S W x j K N v ≤ tollPairBand S W x j K N v := by
  have h (w : ℝ) := (tollCoreBand.compare (K:=K) (N:=N)
    (fun _ _ _ ha hi hb => hx.toll_data_split hs ha hi hb W w)).1
  exact add_le_add (h _) (h _)

theorem Route.toll_pair_core_mono (hx : Route S 0 r x j) (hs : (S ∩ Icc 0 r).Finite)
    (W : ℝ → ℝ) (v : ℝ) (hk : k ≤ K) (hn : N ≤ n) :
    tollPairCore S W x j K N v ≤ tollPairCore S W x j k n v := by
  have h (w : ℝ) := tollCoreBand.mono
    (fun _ _ _ ha hi hb => hx.toll_data_split hs ha hi hb W w) hk hn
  exact add_le_add (h _) (h _)

theorem StableTollBand.stableTollCore (hb : StableTollBand) : StableTollCore := by
  intro ε hε
  obtain ⟨q,hq,hf⟩ := hb ε hε
  refine ⟨q,hq,hf.mono ?_⟩
  intro m hm c hc
  obtain ⟨η,hη,h₁⟩ := hm c hc
  refine ⟨η,hη,?_⟩
  filter_upwards [h₁] with h hh
  filter_upwards [hh,self_mem_nhdsWithin] with u h₂ hu
  refine (measureReal_mono ?_).trans h₂
  intro p hp hpass
  obtain ⟨x,j,hx,ox,hcost⟩ := hpass
  exact hp ⟨x,j,hx,ox,(hx.toll_pair_core (sampleSites_finite 0 0 _ hu) _ _ _ _).trans hcost⟩

end OracleCount.GridCone
