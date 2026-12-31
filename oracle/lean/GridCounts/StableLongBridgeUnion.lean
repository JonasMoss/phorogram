module
public import GridCounts.StableLongBridgeChord
public import GridCounts.StableBlockMeas
import Mathlib.Tactic

/-! # Simultaneous first-hit comparison across exterior predictions

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Disjointize in increasing observation time. The exclusion of all earlier
contacts is still an exterior event when the next contact is tested. No
union-bound factor for the candidate edge or test time is needed.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {ι : Type} {b c a : ℝ} {I : Finset ι}

private theorem trace_union {E : ι → Set (ℝ → ℝ)} {s : ι → ℝ}
    (hs : ∀ i ∈ I, b ≤ s i ∧ s i < c) (hb : 0 ≤ b)
    (hm : ∀ i ∈ I, MeasurableSet (E i)) {k : ι} (hk : k ∈ I)
    (hmax : ∀ i ∈ I, s i ≤ s k) :
    ∃ Q : Set (ℝ → ℝ), MeasurableSet Q ∧
      (⋃ i ∈ I.erase k, outsideTrace (s i) c ⁻¹' E i) = outsideTrace (s k) c ⁻¹' Q := by
  classical
  let X (i : ι) (W : ℝ → ℝ) (v : ℝ) := W (if v ≤ s i then max 0 v else max c v)
  have hx (i) (hi : i ∈ I) (p) : X i (outsideTrace (s k) c p) = outsideTrace (s i) c p := by
    funext v
    unfold X
    split
    · rename_i hv
      rw [outsideTrace_of_le (le_max_left _ _)
        (max_le (hb.trans (hs k hk).1) (hv.trans (hmax i hi)))]
      simp [outsideTrace,hv]
    rename_i hv
    rw [outsideTrace_of_ge (hs k hk).2 (le_max_left _ _)]
    simp [outsideTrace,hv]
  refine ⟨⋃ i ∈ I.erase k, X i ⁻¹' E i, MeasurableSet.biUnion (I.erase k).countable_toSet
    (fun i hi => (hm i (mem_of_mem_erase hi)).preimage
      (Measurable.of_eval fun v => measurable_pi_apply _)),?_⟩
  ext p
  simp only [Set.mem_iUnion,Set.mem_preimage]
  exact exists_congr fun i => exists_congr fun hi => by rw [hx i (mem_of_mem_erase hi)]

theorem longBridge_union {E : ι → Set (ℝ → ℝ)} {s : ι → ℝ}
    {V : Set (Path × Path)} {K : ℝ} (hs : ∀ i ∈ I, b ≤ s i ∧ s i < c) (hb : 0 ≤ b)
    (hm : ∀ i ∈ I, MeasurableSet (E i)) (hv : MeasurableSet V)
    (h : ∀ i ∈ I, ∀ Q : Set (ℝ → ℝ), MeasurableSet Q → Q ⊆ E i →
      let T := outsideTrace (s i) c ⁻¹' Q
      lineLaw.real (T \ V) ≤ K * lineLaw.real (T ∩ V)) :
    let U := ⋃ i ∈ I, outsideTrace (s i) c ⁻¹' E i
    lineLaw.real (U \ V) ≤ K * lineLaw.real (U ∩ V) := by
  classical
  induction I using Finset.strongInductionOn with
  | _ I ih =>
    rcases I.eq_empty_or_nonempty with rfl|hi
    · simp
    obtain ⟨k,hk,hmax⟩ := I.exists_max_image s hi
    obtain ⟨Q,hQ,he⟩ := trace_union hs hb hm hk hmax
    have h₁ := ih (I.erase k) (erase_ssubset hk) (fun i hi => hs i (mem_of_mem_erase hi))
      (fun i hi => hm i (mem_of_mem_erase hi)) (fun i hi => h i (mem_of_mem_erase hi))
    have h₂ := h k hk (E k \ Q) ((hm k hk).diff hQ) Set.sdiff_subset
    let U := ⋃ i ∈ I.erase k, outsideTrace (s i) c ⁻¹' E i
    let T := outsideTrace (s k) c ⁻¹' (E k \ Q)
    have hunion : (⋃ i ∈ I, outsideTrace (s i) c ⁻¹' E i) = U ∪ T := by
      have hT : T = outsideTrace (s k) c ⁻¹' E k \ U := by
        unfold U T
        rw [he,Set.preimage_sdiff]
      rw [hT]
      ext p
      constructor
      · intro hp
        by_cases hu : p ∈ U
        · exact .inl hu
        obtain ⟨i,hi,hp⟩ := Set.mem_iUnion₂.mp hp
        by_cases heq : i = k
        · subst i
          exact .inr ⟨hp,hu⟩
        exact (hu (Set.mem_iUnion₂.mpr ⟨i,mem_erase.mpr ⟨heq,hi⟩,hp⟩)).elim
      rintro (hp|hp)
      · obtain ⟨i,hi,hp⟩ := Set.mem_iUnion₂.mp hp
        exact Set.mem_iUnion₂.mpr ⟨i,mem_of_mem_erase hi,hp⟩
      exact Set.mem_iUnion₂.mpr ⟨k,hk,hp.1⟩
    have hdis : Disjoint (U ∩ V) (T ∩ V) := by
      unfold U T
      rw [he,Set.preimage_sdiff]
      exact Set.disjoint_left.mpr fun _ hx hy => hy.1.2 hx.1
    have ht : MeasurableSet T := ((hm k hk).diff hQ).preimage (measurable_outsideTrace _ _)
    dsimp only
    rw [hunion,Set.union_inter_distrib_right,measureReal_union hdis (ht.inter hv),mul_add,
      Set.union_sdiff_distrib]
    exact (measureReal_union_le _ _).trans (add_le_add h₁ h₂)

end OracleCount.GridCone
