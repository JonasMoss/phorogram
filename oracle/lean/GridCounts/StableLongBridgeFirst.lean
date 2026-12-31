module
public import GridCounts.StableSlideBridge
import Mathlib.Tactic

/-! # First-hit comparison for the split strip

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
If a cell meets a wide band about an exterior chord, count later mesh
points in a narrower split strip. Compare the conditional lower sum with
the upper sum after the first narrow hit, retaining the leading constant.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {E : Set Ω} {H : ℕ → Set Ω} {N : ℕ}

def longBridgeFirst (E : Set Ω) (H : ℕ → Set Ω) (i : ℕ) : Set Ω :=
  (E ∩ H i) \ ⋃ k ∈ range i, H k

theorem measurableSet_longBridgeFirst (he : MeasurableSet E) (hm : ∀ i < N, MeasurableSet (H i))
    (i : ℕ) (hi : i < N) : MeasurableSet (longBridgeFirst E H i) :=
  (he.inter (hm i hi)).diff (MeasurableSet.biUnion (range i).countable_toSet
    fun k hk => hm k ((mem_range.mp hk).trans hi))

omit [MeasurableSpace Ω] in
theorem longBridgeFirst_union (E : Set Ω) (H : ℕ → Set Ω) (N : ℕ) :
    (⋃ i ∈ range N, longBridgeFirst E H i) = E ∩ ⋃ i ∈ range N, H i := by
  ext x
  constructor
  · intro hx
    obtain ⟨i,hi,h⟩ := Set.mem_iUnion₂.mp hx
    exact ⟨h.1.1,Set.mem_iUnion₂.mpr ⟨i,hi,h.1.2⟩⟩
  rintro ⟨he,hx⟩
  obtain ⟨i,hi,h⟩ := Set.mem_iUnion₂.mp hx
  have hex : ∃ k, x ∈ H k := ⟨i,h⟩
  refine Set.mem_iUnion₂.mpr ⟨Nat.find hex,mem_range.mpr
    ((Nat.find_min' hex h).trans_lt (mem_range.mp hi)),⟨he,Nat.find_spec hex⟩,?_⟩
  intro hu
  obtain ⟨k,hk,h'⟩ := Set.mem_iUnion₂.mp hu
  exact Nat.find_min hex (mem_range.mp hk) h'

theorem longBridgeFirst_mass (μ : Measure Ω) [IsProbabilityMeasure μ] (he : MeasurableSet E)
    (hm : ∀ i < N, MeasurableSet (H i)) :
    (∑ i ∈ range N, μ.real (longBridgeFirst E H i)) =
      μ.real (E ∩ ⋃ i ∈ range N, H i) := by
  rw [← longBridgeFirst_union]
  symm
  refine measureReal_biUnion_finset ?_ ?_
  · intro i _ j _ h
    apply Set.disjoint_left.mpr
    intro x hi hj
    rcases h.lt_or_gt with h|h
    · exact hj.2 (Set.mem_iUnion₂.mpr ⟨i,mem_range.mpr h,hi.1.2⟩)
    exact hi.2 (Set.mem_iUnion₂.mpr ⟨j,mem_range.mpr h,hj.1.2⟩)
  · intro i hi
    exact measurableSet_longBridgeFirst he hm i (mem_range.mp hi)

theorem longBridgeFirst_sum {L U : ℕ → ℝ} (he : MeasurableSet E)
    (hm : ∀ i < N, MeasurableSet (H i)) (hu : ∀ i < N, 0 ≤ U i)
    (hlow : ∀ i < N, μ.real E * L i ≤ μ.real (E ∩ H i))
    (hhigh : ∀ i < N, ∀ j < N, i < j →
      μ.real (longBridgeFirst E H i ∩ H j) ≤ μ.real (longBridgeFirst E H i) * U (j-i-1)) :
    μ.real E * (∑ i ∈ range N, L i) ≤
      μ.real (E ∩ ⋃ i ∈ range N, H i) * (1 + ∑ i ∈ range N, U i) := by
  let F := longBridgeFirst E H
  have hone (i : ℕ) (hi : i ∈ range N) :
      (∑ j ∈ range N, μ.real (F i ∩ H j)) ≤ μ.real (F i) * (1 + ∑ j ∈ range N, U j) := by
    rw [← add_sum_erase _ _ hi,mul_add,mul_one,mul_sum]
    apply add_le_add (measureReal_mono Set.inter_subset_left)
    let M := (range N).filter (i < ·)
    have hsub : M ⊆ (range N).erase i := by
      intro j hj
      exact mem_erase.mpr ⟨(mem_filter.mp hj).2.ne',(mem_filter.mp hj).1⟩
    rw [← sum_subset hsub]
    · refine sum_le_sum_of_injOn (fun j => j-i-1) ?_ ?_ ?_ ?_
      · intro j hj k hk he
        have h₁ := (mem_filter.mp hj).2
        have h₂ := (mem_filter.mp hk).2
        dsimp at he
        omega
      · intro k hk
        obtain ⟨j,hj,rfl⟩ := mem_image.mp hk
        exact mem_range.mpr (by have h := mem_range.mp (mem_filter.mp hj).1; omega)
      · intro j hj
        exact hhigh i (mem_range.mp hi) j (mem_range.mp (mem_filter.mp hj).1) (mem_filter.mp hj).2
      exact fun k hk _ => mul_nonneg measureReal_nonneg (hu k (mem_range.mp hk))
    intro j hj hj'
    obtain ⟨hne,hj⟩ := mem_erase.mp hj
    have hlt : j < i := lt_of_le_of_ne (le_of_not_gt fun h => hj' (mem_filter.mpr ⟨hj,h⟩)) hne
    have hempty : F i ∩ H j = ∅ := Set.eq_empty_of_forall_notMem fun x hx =>
      hx.1.2 (Set.mem_iUnion₂.mpr ⟨j,mem_range.mpr hlt,hx.2⟩)
    rw [hempty,measureReal_empty]
  rw [mul_sum,← longBridgeFirst_mass μ he hm,sum_mul]
  refine (sum_le_sum (fun j hj => hlow j (mem_range.mp hj))).trans (le_trans ?_ (sum_le_sum hone))
  rw [sum_comm]
  refine sum_le_sum fun j hj => le_trans ?_ (measureReal_biUnion_finset_le _ _)
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro x hx
  have hmem : x ∈ ⋃ i ∈ range N, F i := by
    unfold F
    rw [longBridgeFirst_union]
    exact ⟨hx.1,Set.mem_iUnion₂.mpr ⟨j,hj,hx.2⟩⟩
  obtain ⟨i,hi,h⟩ := Set.mem_iUnion₂.mp hmem
  exact Set.mem_iUnion₂.mpr ⟨i,hi,h,hx.2⟩

end OracleCount.GridCone
