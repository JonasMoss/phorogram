module

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
import Mathlib.Tactic

/-! # Universal measurability of analytic sets

For each prefix in Baire space, take a measurable hull of the image
of its cylinder. Almost every point of each hull lies in the closure
of that image and in a child hull. The cylinders form a countable
family, so these statements hold simultaneously off a single null
set. Following a branch there recovers a preimage by continuity.
-/

open MeasureTheory Set Filter TopologicalSpace PiNat
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

variable {α : Type*} [MeasurableSpace α] [TopologicalSpace α]
  [OpensMeasurableSpace α] [T2Space α]
local notation "Baire" => (ℕ → ℕ)

omit [TopologicalSpace α] [OpensMeasurableSpace α] [T2Space α] in
private theorem hull_le (μ : Measure α) [SFinite μ] {s t : Set α} (ht : MeasurableSet t)
    (h : s ⊆ t) : toMeasurable μ s ≤ᵐ[μ] t := by
  rw [ae_subset,sdiff_eq,Measure.measure_toMeasurable_inter_of_sfinite ht.compl,
    ← sdiff_eq,sdiff_eq_empty.mpr h,measure_empty]

omit [T2Space α] in
private theorem hull_step (μ : Measure α) [SFinite μ] (f : Baire → α)
    (x : Baire) (n : ℕ) :
    ∀ᵐ y ∂μ, y ∈ toMeasurable μ (f '' cylinder x n) →
      y ∈ closure (f '' cylinder x n) ∧
      ∃ z ∈ cylinder x n, y ∈ toMeasurable μ (f '' cylinder z (n+1)) := by
  let A := fun k => toMeasurable μ (f '' cylinder (Function.update x n k) (n+1))
  have h1 : f '' cylinder x n ⊆ ⋃ k, A k := by
    rw [← iUnion_cylinder_update x n,image_iUnion]
    exact iUnion_mono fun _ => subset_toMeasurable _ _
  have h2 := hull_le μ (MeasurableSet.iUnion fun k => measurableSet_toMeasurable _ _) h1
  filter_upwards [h2,hull_le μ isClosed_closure.measurableSet
    (subset_closure (s := f '' cylinder x n))] with y hy hy' hm
  obtain ⟨k,hk⟩ := mem_iUnion.mp (hy hm)
  exact ⟨hy' hm,_,update_mem_cylinder x n k,hk⟩

omit [T2Space α] in
private theorem hull_all (μ : Measure α) [SFinite μ] (f : Baire → α) :
    ∀ᵐ y ∂μ, ∀ (n : ℕ) (x : Baire), y ∈ toMeasurable μ (f '' cylinder x n) →
      y ∈ closure (f '' cylinder x n) ∧
      ∃ z ∈ cylinder x n, y ∈ toMeasurable μ (f '' cylinder z (n+1)) := by
  filter_upwards [ae_all_iff.mpr (fun n => ae_all_iff.mpr (fun i =>
    hull_step μ f (denseSeq Baire i) n))] with y hy n x
  obtain ⟨i,hi⟩ := (denseRange_denseSeq Baire).exists_mem_open
    (isOpen_cylinder _ x n) ⟨x,self_mem_cylinder _ _⟩
  rw [← mem_cylinder_iff_eq.mp hi]
  exact hy n i

private theorem prefix_trajectory (P : ℕ → Baire → Prop) (h0 : P 0 0)
    (h : ∀ n x, P n x → ∃ z ∈ cylinder x n, P (n+1) z) :
    ∃ u : Baire, ∀ n, ∃ x, P n x ∧ cylinder x n = cylinder u n := by
  choose! step hs ht using h
  let x : ℕ → Baire := Nat.rec 0 step
  have hx (n : ℕ) : P n (x n) := by
    induction n with
    | zero => exact h0
    | succ n ih => exact ht n (x n) ih
  let u : Baire := fun n => x (n+1) n
  have he (m n : ℕ) (hm : m+1 ≤ n) : x n m = u m := by
    induction n,hm using Nat.le_induction with
    | base => rfl
    | succ n hn ih =>
      exact (mem_cylinder_iff.mp (hs n _ (hx n)) m hn).trans ih
  exact ⟨u,fun n => ⟨x n,hx n,mem_cylinder_iff_eq.mp
    (mem_cylinder_iff.mpr fun i hi => he i n hi)⟩⟩

omit [MeasurableSpace α] [OpensMeasurableSpace α] in
private theorem mem_closure_prefix {f : Baire → α} (hf : Continuous f)
    {y : α} {x : Baire} (h : ∀ n, y ∈ closure (f '' cylinder x n)) : f x = y := by
  by_contra hn
  obtain ⟨U,V,ho,hv,hx,hy,hd⟩ := t2_separation hn
  obtain ⟨_,⟨z,n,rfl⟩,hz,hs⟩ := (isTopologicalBasis_cylinders (fun _ => ℕ)).exists_subset_of_mem_open
    (show x ∈ f ⁻¹' U from hx) (ho.preimage hf)
  rw [← mem_cylinder_iff_eq.mp hz] at hs
  obtain ⟨w,hw,hw'⟩ := mem_closure_iff.mp (h n) V hv hy
  exact disjoint_left.mp hd (image_subset_iff.mpr hs hw') hw

private theorem range_null (μ : Measure α) [SFinite μ] {f : Baire → α} (hf : Continuous f) :
    NullMeasurableSet (range f) μ := by
  apply (measurableSet_toMeasurable μ (range f)).nullMeasurableSet.congr
  filter_upwards [hull_all μ f] with y hy
  refine ⟨fun hm => ?_,fun h => subset_toMeasurable _ _ h⟩
  let P : ℕ → Baire → Prop := fun n x => y ∈ toMeasurable μ (f '' cylinder x n)
  have h0 : P 0 0 := by simpa [P] using hm
  obtain ⟨u,hu⟩ := prefix_trajectory P h0 (fun n x h => (hy n x h).2)
  refine ⟨u,mem_closure_prefix hf fun n => ?_⟩
  obtain ⟨x,hx,he⟩ := hu n
  rw [← he]
  exact (hy n x hx).1

/-- Every analytic set is measurable for the completion of any s-finite
measure on a Hausdorff space in which open sets are measurable. -/
theorem analytic_nullMeasurable {S : Set α} (h : AnalyticSet S)
    (μ : Measure α) [SFinite μ] : NullMeasurableSet S μ := by
  obtain ⟨β,hβ,hp,f,hf,rfl⟩ := analyticSet_iff_exists_polishSpace_range.mp h
  cases isEmpty_or_nonempty β
  · rw [range_eq_empty]
    exact MeasurableSet.empty.nullMeasurableSet
  obtain ⟨g,hg,hs⟩ := PolishSpace.exists_nat_nat_continuous_surjective β
  rw [← hs.range_comp f]
  exact range_null μ (hf.comp hg)

end OracleCount.PseudoRegular
