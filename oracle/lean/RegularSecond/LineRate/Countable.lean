module
public import RegularSecond.LineGap.Main

/-! # Countable approximation of arbitrary deterministic grid searches

A countable dense family need not keep points on bin boundaries in
their bins for every sample. Almost surely it does approximate every
grid through grids preserving all bin indices. For each list of indices
and each basic neighbourhood of grids, the possible samples satisfying
the upper-edge constraints form a lower set. Its frontier has volume zero.
The lower-edge constraints are strict and can be imposed by shrinking the
neighbourhood first. No measurability condition on the grid family enters. -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.LineGap
open Noise

variable {f f' : ℝ → ℝ} {Ω : Set ℝ} {n : ℕ} {𝒢 : Set (ℝ × ℝ)}

open TopologicalSpace

theorem sample_ac_volume (hf : WeakDensity f) (n : ℕ) : sampleLaw f n ≪ volume := by
  let μ := volume.withDensity fun x => ENNReal.ofReal (f x)
  have hμ : IsProbabilityMeasure μ := hf.isProbability
  have h : μ ≪ volume := withDensity_absolutelyContinuous _ _
  change (Measure.pi fun _ : Fin n => μ) ≪ volume
  rw [volume_pi]
  induction n with
  | zero => rw [Measure.pi_of_empty,Measure.pi_of_empty]
  | succ n ih =>
    have H := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) 0).symm
    have V := (measurePreserving_piFinSuccAbove
      (fun _ : Fin (n+1) => (volume : Measure ℝ)) 0).symm
    rw [← H.map_eq,← V.map_eq]
    exact (h.prod ih).map H.measurable

private def below (D U : Set (ℝ × ℝ)) (k : Fin n → ℤ) : Set (Fin n → ℝ) :=
  {X | ∃ G ∈ D, G ∈ U ∧ ∀ i, X i ≤ G.2 + (k i + 1) * G.1}

private theorem generic_below (hf : WeakDensity f) (D : Set (ℝ × ℝ)) (n : ℕ) :
    ∀ᵐ X ∂sampleLaw f n, ∀ U ∈ countableBasis (ℝ × ℝ), ∀ k : Fin n → ℤ,
      X ∈ closure (below D U k) → X ∈ below D U k := by
  refine (ae_ball_iff (countable_countableBasis _)).2 fun U _ =>
    ae_all_iff.2 fun k => ?_
  have hd : IsLowerSet (below D U k) := by
    rintro X Y h ⟨G,hG,hU,hY⟩
    exact ⟨G,hG,hU,fun i => (h i).trans (hY i)⟩
  have h : ∀ᵐ X ∂sampleLaw f n, X ∉ frontier (below D U k) := by
    rw [ae_iff]
    simpa using (sample_ac_volume hf n) hd.null_frontier
  filter_upwards [h] with X hX hc
  exact interior_subset (by_contra fun hi => hX ⟨hc,hi⟩)

private theorem below_closure {D U : Set (ℝ × ℝ)} {G : ℝ × ℝ} {X : Fin n → ℝ}
    (hG : G ∈ closure D) (hU : U ∈ 𝓝 G) {k : Fin n → ℤ}
    (h : ∀ i, X i ≤ G.2 + (k i + 1) * G.1) : X ∈ closure (below D U k) := by
  let F (H : ℝ × ℝ) (i : Fin n) := min (X i) (H.2 + (k i + 1) * H.1)
  have hc : Continuous F := continuous_pi fun i => by unfold F; fun_prop
  have e : F G = X := funext fun i => min_eq_left (h i)
  have hn : (𝓝[D] G).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hG
  have ht : Tendsto F (𝓝[D] G) (𝓝 X) := e ▸ (hc.tendsto G).mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto ht ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hU] with H hD hU'
  exact ⟨H,hD,hU',fun _ => min_le_right _ _⟩

theorem countable_search (hf : WeakDensity f) (𝒢 : Set (ℝ × ℝ)) :
    ∃ D : Set (ℝ × ℝ), D.Countable ∧ D ⊆ 𝒢 ∧
      ∀ n : ℕ, ∀ᵐ X ∂sampleLaw f n, ∀ G ∈ 𝒢, 0 < G.1 → ∀ δ > (0:ℝ),
      ∃ H ∈ D, loss f H.1 H.2 X ≤ loss f G.1 G.2 X + δ ∧ dist2 (nrm H) (nrm G) ≤ δ := by
  obtain ⟨D,hD,hDG,hG⟩ := exists_countable_dense_subset 𝒢
  refine ⟨D,hD,hDG,fun n => ?_⟩
  filter_upwards [generic_below hf D n] with X hx G hg hp δ hδ
  refine closure_approx hf hp ⟨{H | ∀ i, bin H.1 H.2 (X i) = bin G.1 G.2 (X i)},?_,
    fun H h => h⟩ hδ
  let k := fun i => bin G.1 G.2 (X i)
  have hk (i) : X i ∈ cell G.1 G.2 (k i) := (bin_eq_iff hp).mp rfl
  refine mem_closure_iff.2 fun V hV hvg => ?_
  have hlo : ∀ᶠ H : ℝ × ℝ in 𝓝 G, ∀ i, H.2 + k i * H.1 < X i :=
    eventually_all.2 fun i =>
      (isOpen_lt (by fun_prop : Continuous fun H : ℝ × ℝ => H.2 + (k i : ℝ) * H.1)
        continuous_const).mem_nhds (hk i).1
  obtain ⟨U,hU,hgu,hs⟩ := (isBasis_countableBasis (ℝ × ℝ)).mem_nhds_iff.1
    (inter_mem (hV.mem_nhds hvg) (inter_mem
      ((isOpen_lt continuous_const continuous_fst).mem_nhds hp) hlo))
  obtain ⟨H,hh,hu,hh'⟩ := hx U hU k (below_closure (hG hg)
    ((isOpen_of_mem_countableBasis hU).mem_nhds hgu) fun i => (hk i).2)
  obtain ⟨h1,h2,h3⟩ := hs hu
  exact ⟨H,h1,hh,fun i => (bin_eq_iff h2).mpr ⟨h3 i,hh' i⟩⟩

end OracleCount.RegularSecond.LineGap
