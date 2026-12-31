module
public import GridCounts.StableTollMeanCriterion
import Mathlib.Tactic

/-! # Domination by a bounded mass of normalized cuts

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Fix the total mass before choosing the list of prices or the mesh.
Neither the number nor the locations of the assigned lengths are fixed.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {S : Set ℝ} {r v h u M B ε q R η : ℝ} {W : ℝ → ℝ}
    {x : ℕ → ℝ} {j m a b i k K N n : ℕ} {I : Finset ℕ} {g : ℕ → ℝ}

def tollPairWeighted (S : Set ℝ) (W : ℝ → ℝ) (x : ℕ → ℝ) (j : ℕ)
    (I : Finset ℕ) (g : ℕ → ℝ) (v : ℝ) :=
  tollWeighted j (tollData S W x (-v)) I g + tollWeighted j (tollData S W x v) I g

def tollDominated (n : ℕ) (u h η ε : ℝ) (I : Finset ℕ) (g : ℕ → ℝ)
    (p : Path × Path) : Prop :=
  let S := latticeSites 0 u
  let L := (n:ℝ)*u
  let t := (1/u)^((1:ℝ)/5)
  let v := linePrice u h
  ∃ x j, Route S 0 (u*n) x j ∧ BestPath S (fee (linePath p) id 0) x j ∧
    tollPairMean S (linePath p) x j ⌈η*t⌉₊ v ≤
      h*ε*L*u + tollPairWeighted S (linePath p) x j I g v

/-- The mass bound precedes the price list. A common mixture for the
list may depend on the mesh, but is fixed before the path is drawn. -/
def StableTollDomination : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ q > (0:ℝ), ∃ᶠ m : ℕ in atTop, ∃ M > (0:ℝ),
    ∀ K₀ : ℕ, ∀ ρ > (0:ℝ), ∀ n : ℕ, 0 < n →
    ∃ᶠ a in 𝓝[>] (0:ℝ), ∃ η > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ),
      let t := (1/u)^((1:ℝ)/5)
      ∃ (I : Finset ℕ) (g : ℕ → ℝ), (∑ i ∈ I, g i) ≤ M ∧
        (∀ i ∈ I, 0 ≤ g i) ∧ (∀ i ∈ I, K₀ ≤ i+1 ∧ (i+1:ℝ)/t ≤ ρ) ∧
        ∀ f < n, lineLaw.real {p |
          ¬ tollDominated (m*⌈(m:ℝ)/u⌉₊) u (2*(a/2^f)) η ε I g p} ≤ 1-q

theorem tollMeanSuccess.mono {p : Path × Path} {d : ℝ}
    (hm : tollMeanSuccess k u h η ε p) (hu : 0 < u) (hd : 0 < d) (hh : d ≤ h) :
    tollMeanSuccess k u d η ε p := by
  obtain ⟨x,j,hx,ox,hc⟩ := hm
  exact ⟨x,j,hx,ox,hx.toll_pair_mean_scale (sampleSites_finite 0 0 _ hu) ox hd hh hc⟩

theorem tollMeanSuccess.empty {p : Path × Path}
    (hm : tollMeanSuccess k u h η ε p) :
    tollDominated k u h η ε ∅ (fun _ => 0) p := by
  simpa [tollMeanSuccess,tollDominated,tollPairWeighted,tollWeighted] using hm

theorem StableTollMean.stableTollCover (ht : StableTollMean) : StableTollDomination := by
  intro ε hε
  obtain ⟨q,hq,hf⟩ := ht ε hε
  refine ⟨q,hq,hf.mono ?_⟩
  rintro m ⟨η,hη,h,hh,hm⟩
  refine ⟨1,one_pos,?_⟩
  intro K₀ ρ _ n _
  apply Eventually.frequently
  filter_upwards [Ioo_mem_nhdsGT (half_pos hh)] with a ha
  refine ⟨η,hη,?_⟩
  filter_upwards [hm,self_mem_nhdsWithin] with u hu hu' t
  refine ⟨∅,fun _ => 0,by simp,by simp,by simp,?_⟩
  intro f _
  refine (measureReal_mono ?_).trans hu
  intro p hp hpass
  have h₀ := ha.1
  have h₁ : a/2^f ≤ a := div_le_self h₀.le (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))
  exact hp (hpass.mono hu' (by positivity) (by linarith only [h₁,ha.2])).empty

end OracleCount.GridCone
