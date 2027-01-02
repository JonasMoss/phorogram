module
public import GridCounts.StableBlockEventCongr
import Mathlib.Tactic

/-! # Measurability of the block witnesses

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
For a fixed route sum the indicators of contact over the window
sites. The resulting counts decide which blocks are eligible. The
route test then takes the union over the possible optimal paths.
-/

open Finset MeasureTheory
open Set (Icc ofPred_exists ofPred_forall)
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone.BlockSpec

open OracleCount.Penalised.Local

variable {P : BlockSpec} {Ω : Type*} [MeasurableSpace Ω] {W : Ω → ℝ → ℝ}
  {k j i : ℕ} {x : ℕ → ℝ}

private theorem measurableSet_points_mem
    (hw : ∀ a ∈ latticeSites 0 P.u ∩ Icc 0 (P.u*k), Measurable (fun ω => W ω a))
    (hx : Route (latticeSites 0 P.u) 0 (P.u*k) x j)
    (hi : i+P.d ≤ j) (h z : ℝ) :
    MeasurableSet {ω | z ∈ P.points h (W ω) x i} := by
  simp only [points,mem_biUnion,stripPoints,mem_filter]
  rw [ofPred_exists]
  refine MeasurableSet.iUnion fun v => ?_
  by_cases hv : v ∈ Ico i (i+P.d)
  · by_cases hz : z ∈ stripGrid P.hu (x v) (x (v+1))
    · obtain ⟨hs,h₁,h₂⟩ := stripGrid_mem P.hu hz
      have hvj := (mem_Ico.mp hv).2.trans_le hi
      have ha := hx.site hvj.le
      have hb := hx.site hvj
      have hZ : z ∈ latticeSites 0 P.u ∩ Icc 0 (P.u*k) :=
        ⟨hs,by linarith only [ha.2.1,h₁,P.hu],by linarith only [hb.2.2,h₂,P.hu]⟩
      have hm₁ := hw _ ha
      have hm₂ := hw (x (v+1)) hb
      have hm₃ := hw _ hZ
      simp only [hv,hz,true_and,splitChord]
      exact measurableSet_le (by fun_prop) measurable_const
    · simp [hz]
  · simp [hv]

private theorem measurable_points_card
    (hw : ∀ a ∈ latticeSites 0 P.u ∩ Icc 0 (P.u*k), Measurable (fun ω => W ω a))
    (hx : Route (latticeSites 0 P.u) 0 (P.u*k) x j)
    (hi : i+P.d ≤ j) (h : ℝ) :
    Measurable (fun ω => (P.points h (W ω) x i).card) := by
  let C z := {ω | z ∈ P.points h (W ω) x i}
  have hsub (ω) : P.points h (W ω) x i ⊆ stableGrid k P.hu := by
    intro z hz
    obtain ⟨v,_,hv,hs,h₁,h₂,_⟩ := points_mem hz
    have hvj := hv.trans_le hi
    exact (sampleSites_finite 0 0 (P.u*k) P.hu).mem_toFinset.mpr
      ⟨hs,(hx.site hvj.le).2.1.trans h₁.le,h₂.le.trans (hx.site hvj).2.2⟩
  have he : (fun ω => (P.points h (W ω) x i).card) =
      fun ω => ∑ z ∈ stableGrid k P.hu, (C z).indicator (fun _ => (1:ℕ)) ω := by
    funext ω
    simp [Set.indicator,C,inter_eq_right.mpr (hsub ω)]
  rw [he]
  exact Finset.measurable_sum _ fun z _ =>
    measurable_const.indicator (measurableSet_points_mem hw hx hi h z)

private theorem measurableSet_sites_mem
    (hw : ∀ a ∈ latticeSites 0 P.u ∩ Icc 0 (P.u*k), Measurable (fun ω => W ω a))
    (hx : Route (latticeSites 0 P.u) 0 (P.u*k) x j) (r : ℕ) (h z : ℝ) :
    MeasurableSet {ω | z ∈ P.sites (W ω) x j r h} := by
  have hc (i) : MeasurableSet {ω | P.clear (W ω) x j i} := by
    by_cases hi : i+P.d ≤ j
    · simp only [clear,hi,true_and,← card_eq_zero]
      exact (MeasurableSet.const _).inter
        (measurableSet_eq_fun (measurable_points_card hw hx hi _) measurable_const)
    · simp [clear,hi]
  have hl (i) : MeasurableSet {ω | P.later (W ω) x j i} := by
    unfold later
    rw [ofPred_forall]
    exact MeasurableSet.iInter fun v => MeasurableSet.imp (MeasurableSet.const _)
      (MeasurableSet.imp (MeasurableSet.const _) (hc _).compl)
  simp only [sites,mem_biUnion,level,mem_filter]
  rw [ofPred_exists]
  refine MeasurableSet.iUnion fun i => ?_
  by_cases hi : i+P.d ≤ j
  · simp only [hi,true_and]
    have hp := measurable_points_card hw hx hi
    exact ((MeasurableSet.const _).inter ((MeasurableSet.const _).inter
      ((MeasurableSet.const _).inter ((hl i).inter
        ((measurableSet_le (hp _) measurable_const).inter
          (measurableSet_eq_fun (hp _) measurable_const)))))).inter
        (measurableSet_points_mem hw hx hi h z)
  · simp [hi]

theorem witness_measurable (P : BlockSpec) (k r : ℕ) (h z : ℝ)
    {Ω : Type*} [MeasurableSpace Ω] {W : Ω → ℝ → ℝ}
    (hw : ∀ a ∈ latticeSites 0 P.u ∩ Icc 0 (P.u*k), Measurable (fun ω => W ω a)) :
    MeasurableSet {ω | P.witness k r h z (W ω)} := by
  refine measurableSet_optimal_route (sampleSites_finite _ _ _ P.hu) hw
    (fun ω x j => z ∈ P.sites (W ω) x j r h)
    (fun _ _ hx => measurableSet_sites_mem hw hx r h z) ?_
  intro x y j _ _ he ω hz
  rwa [← P.sites_congr r h he]

theorem measurableSet_event (P : BlockSpec) (k r : ℕ) (h z : ℝ) :
    MeasurableSet (P.event k r h z) :=
  P.witness_measurable k r h z (W:=linePath) (fun _ _ => by unfold linePath; fun_prop)

end OracleCount.GridCone.BlockSpec
