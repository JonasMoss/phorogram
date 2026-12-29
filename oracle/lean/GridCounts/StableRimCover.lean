module
public import GridCounts.StableRimCharge
public import GridCounts.StableRimBudget
public import GridCounts.StableBlockMeas
public import GridCounts.StableRimFirst
import Mathlib.Tactic

/-! # A small set containing the endpoint contacts on every optimum

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Use n disjoint shifts per site. For every optimum with a bounded pool in the enlarged strip, the initial contacts outside its first bin pass the source test almost surely. Control the first bin separately.
-/

open Real Set MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {u r s H H' B z : ℝ} {W : ℝ → ℝ} {x : ℕ → ℝ} {j : ℕ}

theorem rimSource_of_selected (hu : 0 < u) (sel : RimChoice)
    (hf : uniqueFirst (latticeSites 0 u) (fee W id 0))
    (hx : Route (latticeSites 0 u) 0 r x j)
    (hb : BestPath (latticeSites 0 u) (fee W id 0) x j)
    (hsize : ((rimPool hu s H' W (sel.1 (routeEdges x j))).card:ℝ) ≤ B)
    (hz : z ∈ rimPool hu s H W (sel.1 (routeEdges x j))) :
    rimSource hu r s H H' B z W sel := by
  constructor
  · obtain ⟨e,he,hz⟩ := Finset.mem_biUnion.mp hz
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp (sel.2 _ (Finset.mem_filter.mp he).1)
    have hi' := (Finset.mem_Ico.mp hi).2
    obtain ⟨hg,hl,hr⟩ := stripGrid_mem hu (Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).1
    change x i + u ≤ z at hl
    change z ≤ x (i+1)-u at hr
    exact ⟨hg,(hx.site hi'.le).2.1.trans_lt ((lt_add_of_pos_right _ hu).trans_le hl),
      hr.trans_lt ((sub_lt_self _ hu).trans_le (hx.site hi').2.2)⟩
  intro y m hy ho
  obtain ⟨rfl,he⟩ := hf.route_eq hx hy hb ho
  have heq : routeEdges x j = routeEdges y j := by
    refine Finset.image_congr fun i hi => ?_
    have hi' := (Finset.mem_Ico.mp hi).2
    exact Prod.ext (he i hi'.le) (he (i+1) hi')
  rw [← heq]
  exact ⟨hz,hsize⟩

theorem rimSource_of_optimal (hu : 0 < u)
    (hf : uniqueFirst (latticeSites 0 u) (fee W id 0))
    (hx : Route (latticeSites 0 u) 0 r x j)
    (hb : BestPath (latticeSites 0 u) (fee W id 0) x j)
    (hsize : ((rimPool hu s H' W (routeEdges x j)).card:ℝ) ≤ B)
    (hz : z ∈ rimPool hu s H W (routeEdges x j)) :
    rimSource hu r s H H' B z W := by
  exact rimSource_of_selected hu rimFull hf hx hb hsize hz

def rimAll {u : ℝ} (hu : 0 < u) (s H : ℝ) (W : ℝ → ℝ) (x : ℕ → ℝ) (j : ℕ) :=
  (Finset.range j).biUnion fun i => rimPoints hu s H W (x i) (x (i+1))

theorem Route.rimAll_le {k : ℕ} (hu : 0 < u)
    (hf : uniqueFirst (latticeSites 0 u) (fee W id 0))
    (hx : Route (latticeSites 0 u) 0 (u*k) x j)
    (hb : BestPath (latticeSites 0 u) (fee W id 0) x j)
    (hsize : ((rimPool hu s H' W (routeEdges x j)).card:ℝ) ≤ B) :
    (rimAll hu s H W x j).card ≤
      (rimPoints hu s H W (x 0) (x 1)).card +
      ((stableGrid k hu).filter fun z => rimSource hu (u*k) s H H' B z W).card := by
  refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
  intro z hz
  obtain ⟨i,hi,hz⟩ := Finset.mem_biUnion.mp hz
  have hi' := Finset.mem_range.mp hi
  by_cases he : i = 0
  · subst i
    exact Finset.mem_union_left _ hz
  have hn : x i ≠ 0 := (hx.left.symm.trans_lt (hx.mono (Nat.zero_le _) hi'.le (Nat.pos_of_ne_zero he))).ne'
  have hm := rimSource_of_optimal hu hf hx hb hsize (s:=s) (H:=H) (z:=z) (Finset.mem_biUnion.mpr
    ⟨(x i,x (i+1)),Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
      ⟨i,Finset.mem_Ico.mpr ⟨by omega,hi'⟩,rfl⟩,hn⟩,hz⟩)
  exact Finset.mem_union_right _ (Finset.mem_filter.mpr
    ⟨(sampleSites_finite 0 0 (u*k) hu).mem_toFinset.mpr
      ⟨hm.1.1,Ioo_subset_Icc_self hm.1.2⟩,hm⟩)

end OracleCount.GridCone
