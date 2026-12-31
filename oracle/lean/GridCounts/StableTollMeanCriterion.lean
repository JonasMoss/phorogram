module
public import GridCounts.StableTollMean
import Mathlib.Tactic

/-! # One positive price and one length fraction suffice

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Both constants can depend on the tolerance and the window. Neither
may depend on the mesh. The local mean propagates to all smaller prices.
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

def tollMeanSuccess (n : ℕ) (u h η ε : ℝ) (p : Path × Path) : Prop :=
  let S := latticeSites 0 u
  let L := (n:ℝ)*u
  let t := (1/u)^((1:ℝ)/5)
  ∃ x j, Route S 0 (u*n) x j ∧ BestPath S (fee (linePath p) id 0) x j ∧
    tollPairMean S (linePath p) x j ⌈η*t⌉₊ (linePrice u h) ≤ h*ε*L*u

def StableTollMean : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ q > (0:ℝ), ∃ᶠ m : ℕ in atTop, ∃ η > (0:ℝ), ∃ h > (0:ℝ),
    ∀ᶠ u in 𝓝[>] (0:ℝ),
      lineLaw.real {p | ¬ tollMeanSuccess (m*⌈(m:ℝ)/u⌉₊) u h η ε p} ≤ 1-q

theorem tollGainSuccess.mean {p : Path × Path} (hg : tollGainSuccess n u h ε p)
    (hu : 0 < u) (hη : 0 < η) : tollMeanSuccess n u h η ε p := by
  obtain ⟨x,j,hx,ox,hc⟩ := hg
  have hN : 0 < ⌈η*((1/u)^((1:ℝ)/5))⌉₊ := Nat.ceil_pos.mpr (by positivity)
  have hs := sampleSites_finite 0 0 (u*n) hu
  exact ⟨x,j,hx,ox,(add_le_add (hx.toll_average_le hs hN le_rfl _ _)
    (hx.toll_average_le hs hN le_rfl _ _)).trans hc⟩

theorem NoJump.stableTollMean (hj : NoJump) : StableTollMean := by
  intro ε hε
  refine ⟨1/2,by norm_num,Eventually.frequently ?_⟩
  filter_upwards [hj.toll_gain_success hε] with m hm
  obtain ⟨h,hh,hh'⟩ := (hm.and self_mem_nhdsWithin).exists
  refine ⟨1,one_pos,h,hh',?_⟩
  filter_upwards [hh,self_mem_nhdsWithin] with u hu hu'
  refine (measureReal_mono ?_).trans (hu.trans_eq (by norm_num))
  exact fun p hp hpass => hp (hpass.mean hu' one_pos)

theorem Route.toll_pair_band_mean (hx : Route S 0 r x j) (hs : (S ∩ Icc 0 r).Finite)
    (W : ℝ → ℝ) (v : ℝ) (hK : 0 < K) (N : ℕ) :
    tollPairBand S W x j K N v ≤ tollPairMean S W x j N v := by
  have h (w : ℝ) :
      tollBand j N (tollData S W x w) K N ≤ tollAverage j N (tollData S W x w) N := by
    by_cases hn : K ≤ N
    · rw [tollBand.eq (hx.toll_diag W w) hK hn le_rfl]
      exact sub_le_self _ (hx.toll_average_nonneg hs _ _ _ _)
    simpa [tollBand,Finset.Ico_eq_empty_of_le (lt_of_not_ge hn).le] using
      hx.toll_average_nonneg hs N N W w
  exact add_le_add (h _) (h _)

theorem StableTollMean.stableTollBand (ht : StableTollMean) : StableTollBand := by
  intro ε hε
  obtain ⟨q,hq,hf⟩ := ht ε hε
  refine ⟨q,hq,hf.mono ?_⟩
  rintro m ⟨η,hη,h,hh,hm⟩ c hc
  refine ⟨η,hη,?_⟩
  filter_upwards [Ioo_mem_nhdsGT hh] with d hd
  filter_upwards [hm,self_mem_nhdsWithin] with u hu hu'
  refine (measureReal_mono ?_).trans hu
  intro p hp hpass
  obtain ⟨x,j,hx,ox,hg⟩ := hpass
  have hs := sampleSites_finite 0 0 (u*(m*⌈(m:ℝ)/u⌉₊:ℕ)) (show 0 < u from hu')
  exact hp ⟨x,j,hx,ox,(hx.toll_pair_band_mean hs _ _
    (Nat.ceil_pos.mpr (div_pos hc hd.1)) _).trans
    (hx.toll_pair_mean_scale hs ox hd.1 hd.2.le hg)⟩

theorem noJump_iff_stableTollMean : NoJump ↔ StableTollMean :=
  ⟨NoJump.stableTollMean,fun h => noJump_iff_stableTollBand.mpr h.stableTollBand⟩

end OracleCount.GridCone
