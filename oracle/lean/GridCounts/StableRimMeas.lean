module
public import GridCounts.StableRimPool
import Mathlib.Tactic

/-! # Measurability of the two tests for shifting an endpoint contact

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
A pool is a function of the set of edges. For each possible edge set,
count the pool by summing membership indicators on the finite lattice.
The target test only needs this count on routes avoiding the site.
-/

open Finset MeasureTheory
open Set (Icc ofPred_exists)
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {u r c : ℝ} {x : ℕ → ℝ} {j : ℕ}

private theorem rimGrid_in_window (hu : 0 < u) {s z : ℝ}
    (hx : Route (latticeSites 0 u) 0 r x j) {e : ℝ × ℝ}
    (he : e ∈ routeEdges x j) (hz : z ∈ rimGrid hu s e.1 e.2) :
    e.1 ∈ latticeSites 0 u ∩ Icc 0 r ∧ e.2 ∈ latticeSites 0 u ∩ Icc 0 r ∧
      z ∈ latticeSites 0 u ∩ Icc 0 r := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp he
  have hij := (mem_Ico.mp hi).2
  have ha := hx.site hij.le
  have hb := hx.site hij
  obtain ⟨hs,h₁,h₂⟩ := stripGrid_mem hu (mem_filter.mp hz).1
  dsimp at h₁ h₂
  exact ⟨ha,hb,hs,by linarith only [ha.2.1,h₁,hu],by linarith only [hb.2.2,h₂,hu]⟩

section
variable {W V : ℝ → ℝ}

private theorem rimPool_add (hu : 0 < u)
    (he : ∀ a ∈ latticeSites 0 u ∩ Icc 0 r, V a = W a + c)
    (hx : Route (latticeSites 0 u) 0 r x j) (s H : ℝ) (sel : RimChoice) :
    rimPool hu s H W (sel.1 (routeEdges x j)) = rimPool hu s H V (sel.1 (routeEdges x j)) := by
  refine biUnion_congr rfl fun e h => filter_congr fun z hz => ?_
  obtain ⟨ha,hb,hz'⟩ := rimGrid_in_window hu hx (sel.2 _ (mem_filter.mp h).1) hz
  unfold splitChord
  rw [he _ hz',he _ ha,he _ hb,add_sub_add_right_eq_sub]
  ring_nf

theorem rimSource_congr (hu : 0 < u)
    (he : ∀ a ∈ latticeSites 0 u ∩ Icc 0 r, V a = W a + c) (s H H' B z : ℝ) (sel : RimChoice := rimFull) :
    rimSource hu r s H H' B z W sel ↔ rimSource hu r s H H' B z V sel := by
  have he' : ∀ a ∈ latticeSites 0 u ∩ Icc 0 r, W a = V a + (-c) := by
    intro a ha
    rw [he _ ha]; ring
  refine and_congr_right fun _ => ?_
  constructor
  · intro h x j hx hb
    rw [← rimPool_add hu he hx s H sel,← rimPool_add hu he hx s H' sel]
    exact h hx (hx.best_height_shift he' hb)
  · intro h x j hx hb
    rw [rimPool_add hu he hx s H sel,rimPool_add hu he hx s H' sel]
    exact h hx (hx.best_height_shift he hb)

theorem rimTarget_congr (hu : 0 < u)
    (he : ∀ a ∈ latticeSites 0 u ∩ Icc 0 r, V a = W a + c) (s H' B z : ℝ) (sel : RimChoice := rimFull) :
    rimTarget hu r s H' B z W sel ↔ rimTarget hu r s H' B z V sel := by
  have he' : ∀ a ∈ latticeSites 0 u ∩ Icc 0 r, W a = V a + (-c) := by
    intro a ha
    rw [he _ ha]; ring
  constructor
  · intro h x j hx hb
    rw [← rimPool_add hu he hx s H' sel]
    exact h hx (hx.best_height_shift he' hb)
  · intro h x j hx hb
    rw [rimPool_add hu he hx s H' sel]
    exact h hx (hx.best_height_shift he hb)

end

variable {Ω : Type*} [MeasurableSpace Ω] {W : Ω → ℝ → ℝ}

private theorem measurableSet_mem_rimPool (hu : 0 < u)
    (hw : ∀ a ∈ latticeSites 0 u ∩ Icc 0 r, Measurable (fun ω => W ω a))
    (hx : Route (latticeSites 0 u) 0 r x j) (s H z : ℝ) (sel : RimChoice) :
    MeasurableSet {ω | z ∈ rimPool hu s H (W ω) (sel.1 (routeEdges x j))} := by
  simp only [rimPool,mem_biUnion]
  rw [ofPred_exists]
  simp_rw [← exists_prop,ofPred_exists]
  refine MeasurableSet.biUnion ((sel.1 (routeEdges x j)).filter fun e => e.1 ≠ 0).countable_toSet ?_
  intro e he
  by_cases hz : z ∈ rimGrid hu s e.1 e.2
  · obtain ⟨ha,hb,hz'⟩ := rimGrid_in_window hu hx (sel.2 _ (mem_filter.mp he).1) hz
    have hm₁ := hw _ ha
    have hm₂ := hw _ hb
    have hm₃ := hw _ hz'
    have hres : Measurable (fun ω => |W ω z - splitChord (W ω) z e.1 e.2|) := by
      unfold splitChord
      fun_prop
    simpa [rimPoints,hz] using measurableSet_le hres (measurable_const (a:=H))
  · simp [rimPoints,hz]

private theorem measurable_rimPool_card (hu : 0 < u)
    (hw : ∀ a ∈ latticeSites 0 u ∩ Icc 0 r, Measurable (fun ω => W ω a))
    (hx : Route (latticeSites 0 u) 0 r x j) (s H : ℝ) (sel : RimChoice) :
    Measurable (fun ω => (rimPool hu s H (W ω) (sel.1 (routeEdges x j))).card) := by
  let C z := {ω | z ∈ rimPool hu s H (W ω) (sel.1 (routeEdges x j))}
  let F := (sampleSites_finite 0 0 r hu).toFinset
  have hsub (ω) : rimPool hu s H (W ω) (sel.1 (routeEdges x j)) ⊆ F := by
    intro z hz
    obtain ⟨e,he,h⟩ := mem_biUnion.mp hz
    exact (sampleSites_finite 0 0 r hu).mem_toFinset.mpr
      (rimGrid_in_window hu hx (sel.2 _ (mem_filter.mp he).1) (mem_filter.mp h).1).2.2
  have he : (fun ω => (rimPool hu s H (W ω) (sel.1 (routeEdges x j))).card) =
      fun ω => ∑ z ∈ F, (C z).indicator (fun _ => (1:ℕ)) ω := by
    funext ω
    simp [Set.indicator,C,inter_eq_right.mpr (hsub ω)]
  rw [he]
  exact Finset.measurable_sum _ fun z _ =>
    measurable_const.indicator (measurableSet_mem_rimPool hu hw hx s H z sel)

private theorem measurable_rim_test (hu : 0 < u)
    (hw : ∀ a ∈ latticeSites 0 u ∩ Icc 0 r, Measurable (fun ω => W ω a))
    (s H H' B z : ℝ) (P : (ℕ → ℝ) → ℕ → Prop) (sel : RimChoice) :
    MeasurableSet {ω | ∀ ⦃x j⦄, Route (latticeSites 0 u) 0 r x j → P x j →
      BestPath (latticeSites 0 u) (fee (W ω) id 0) x j →
      z ∈ rimPool hu s H (W ω) (sel.1 (routeEdges x j)) ∧
      ((rimPool hu s H' (W ω) (sel.1 (routeEdges x j))).card:ℝ) ≤ B} := by
  refine measurable_optimal_edges (sampleSites_finite 0 0 r hu) hw P
    (Q := fun ω E => z ∈ rimPool hu s H (W ω) (sel.1 E) ∧
      ((rimPool hu s H' (W ω) (sel.1 E)).card:ℝ) ≤ B) ?_
  rintro _ ⟨x,j,hx,_,rfl⟩
  have hcast : Measurable (fun n : ℕ => (n:ℝ)) := measurable_of_countable _
  exact (measurableSet_mem_rimPool hu hw hx s H z sel).inter
    (measurableSet_le (hcast.comp (measurable_rimPool_card hu hw hx s H' sel)) measurable_const)

theorem measurableSet_rimSource (hu : 0 < u)
    (hw : ∀ a ∈ latticeSites 0 u ∩ Icc 0 r, Measurable (fun ω => W ω a))
    (s H H' B z : ℝ) (sel : RimChoice := rimFull) :
    MeasurableSet {ω | rimSource hu r s H H' B z (W ω) sel} := by
  have h := measurable_rim_test hu hw s H H' B z (fun _ _ => True) sel
  refine ((MeasurableSet.const (α:=Ω) (z ∈ latticeSites 0 u ∩ Set.Ioo 0 r)).inter h).congr ?_
  ext ω
  simp [rimSource]

theorem measurableSet_rimTarget (hu : 0 < u)
    (hw : ∀ a ∈ latticeSites 0 u ∩ Icc 0 r, Measurable (fun ω => W ω a))
    (s H' B z : ℝ) (sel : RimChoice := rimFull) :
    MeasurableSet {ω | rimTarget hu r s H' B z (W ω) sel} := by
  refine (measurable_rim_test hu hw s H' H' B z (avoiding z) sel).congr ?_
  ext ω
  simp only [Set.mem_ofPred_eq,avoiding,rimTarget]
  constructor
  · intro h x j hx hb
    exact or_iff_not_imp_left.mpr fun hn => h hx hn hb
  · intro h x j hx hn hb
    exact (h hx hb).resolve_left hn

end OracleCount.GridCone
