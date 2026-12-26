module
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
public import Mathlib.MeasureTheory.Measure.NullMeasurable
import Mathlib.Tactic

/-! Analytic sets belong to the completion of every finite Borel measure.
The proof also applies to s-finite measures. We use the cylinder basis
of Baire space and almost-everywhere minimality of measurable hulls. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.ScanAnalytic
open MeasureTheory Filter Set PiNat TopologicalSpace

private abbrev SeqN := ℕ → ℕ

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]

private theorem hull_le {s t : Set X} (h : s ⊆ t) (ht : MeasurableSet t) :
    toMeasurable μ s ≤ᵐ[μ] t := by
  rw [ae_subset,sdiff_eq,Measure.measure_toMeasurable_inter_of_sfinite ht.compl,
      ← sdiff_eq,sdiff_eq_empty.mpr h,measure_empty]

variable [TopologicalSpace X] [OpensMeasurableSpace X]

/-- Membership in a hull implies membership in the closure and in
one of the next-level hulls, apart from a null set. -/
private theorem descend (f : SeqN → X) (x : SeqN) (n : ℕ) :
    ∀ᵐ y ∂μ, y ∈ toMeasurable μ (f '' cylinder x n) →
      y ∈ closure (f '' cylinder x n) ∧
      ∃ z ∈ cylinder x n, y ∈ toMeasurable μ (f '' cylinder z (n+1)) := by
  let U := fun k => f '' cylinder (Function.update x n k) (n+1)
  have hs : f '' cylinder x n ⊆ ⋃ k, toMeasurable μ (U k) := by
    rw [← iUnion_cylinder_update x n,image_iUnion]
    exact iUnion_mono fun k => subset_toMeasurable μ (U k)
  have ht : MeasurableSet (⋃ k, toMeasurable μ (U k)) :=
    MeasurableSet.iUnion fun _ => measurableSet_toMeasurable ..
  have hc : f '' cylinder x n ⊆ closure (f '' cylinder x n) := subset_closure
  filter_upwards [hull_le (μ := μ) hc isClosed_closure.measurableSet,
    hull_le hs ht] with y hy hz h
  obtain ⟨k,hk⟩ := mem_iUnion.mp (hz h)
  exact ⟨hy h,Function.update x n k,update_mem_cylinder x n k,hk⟩

private theorem descend_all (f : SeqN → X) :
    ∀ᵐ y ∂μ, ∀ (n : ℕ) (x : SeqN), y ∈ toMeasurable μ (f '' cylinder x n) →
      y ∈ closure (f '' cylinder x n) ∧
      ∃ z ∈ cylinder x n, y ∈ toMeasurable μ (f '' cylinder z (n+1)) := by
  refine ae_all_iff.mpr fun n => ?_
  have hd := ae_all_iff.mpr (fun i => descend (μ := μ) f (denseSeq SeqN i) n)
  filter_upwards [hd] with y hy x
  obtain ⟨i,hi⟩ := (denseRange_denseSeq SeqN).exists_mem_open
    (isOpen_cylinder (fun _ => ℕ) x n) ⟨x,self_mem_cylinder x n⟩
  rw [← mem_cylinder_iff_eq.mp hi]
  exact hy i

/-- A branch can be read off from the first coordinate at which
each successive refinement makes a choice. -/
private theorem branch {P : ℕ → SeqN → Prop} (base : P 0 (fun _ => 0))
    (step : ∀ n x, P n x → ∃ z ∈ cylinder x n, P (n+1) z) :
    ∃ x : SeqN, ∀ n, ∃ z, P n z ∧ cylinder x n = cylinder z n := by
  have h (n : ℕ) (x : {z // P n z}) :
      ∃ y : {z // P (n+1) z}, y.val ∈ cylinder x.val n := by
    obtain ⟨z,hz,hp⟩ := step n _ x.property
    exact ⟨⟨z,hp⟩,hz⟩
  choose nextNode hn using h
  let b : ∀ n, {z // P n z} := Nat.rec ⟨fun _ => 0,base⟩ nextNode
  have hstep (n : ℕ) : (b (n+1)).val ∈ cylinder (b n).val n := hn n (b n)
  let x : SeqN := fun i => (b (i+1)).val i
  have hx (i n : ℕ) (hi : i+1 ≤ n) : x i = (b n).val i := by
    induction n,hi using Nat.le_induction with
    | base => rfl
    | succ n h ih => exact ih.trans (mem_cylinder_iff.mp (hstep n) i h).symm
  exact ⟨x,fun n => ⟨_,(b n).property,mem_cylinder_iff_eq.mp (fun i hi => hx i n hi)⟩⟩

variable [T2Space X]

omit [MeasurableSpace X] [OpensMeasurableSpace X] in
private theorem attained {f : SeqN → X} (hf : Continuous f) (x : SeqN) {y : X}
    (h : ∀ n, y ∈ closure (f '' cylinder x n)) : f x = y := by
  by_contra hne
  obtain ⟨U,V,hu,hv,hx,hy,hd⟩ := t2_separation hne
  obtain ⟨_,⟨z,n,rfl⟩,hz,hs⟩ := (isTopologicalBasis_cylinders (fun _ => ℕ))
    |>.exists_subset_of_mem_open (show x ∈ f ⁻¹' U from hx) (hu.preimage hf)
  rw [← mem_cylinder_iff_eq.mp hz] at hs
  obtain ⟨_,hV,w,hw,rfl⟩ := mem_closure_iff.mp (h n) V hv hy
  exact disjoint_left.mp hd (hs hw) hV


private theorem null_range {f : SeqN → X} (hf : Continuous f) :
    NullMeasurableSet (range f) μ := by
  refine (measurableSet_toMeasurable μ (range f)).nullMeasurableSet.congr ?_
  filter_upwards [descend_all (μ := μ) f] with y hy
  refine ⟨fun h => ?_, fun h => subset_toMeasurable μ (range f) h⟩
  let P : ℕ → SeqN → Prop := fun n x => y ∈ toMeasurable μ (f '' cylinder x n)
  have h₀ : P 0 (fun _ => 0) := by
    simpa only [P,cylinder_zero,image_univ] using h
  obtain ⟨x,hx⟩ := branch h₀ fun n z hz => (hy n z hz).2
  refine ⟨x,attained hf x ?_⟩
  intro n
  obtain ⟨z,hz,he⟩ := hx n
  rw [he]
  exact (hy n z hz).1

/-- In particular every analytic subset of a Polish space is
measurable for the completion of each finite Borel measure. -/
theorem null {s : Set X} (hs : AnalyticSet s) : NullMeasurableSet s μ := by
  obtain ⟨Y,hY,hp,f,hf,rfl⟩ := analyticSet_iff_exists_polishSpace_range.mp hs
  cases isEmpty_or_nonempty Y
  · rw [range_eq_empty]
    exact MeasurableSet.empty.nullMeasurableSet
  obtain ⟨g,hg,hsur⟩ := PolishSpace.exists_nat_nat_continuous_surjective Y
  rw [← hsur.range_comp f]
  exact null_range (hf.comp hg)

/-- A measurable image of a Borel set, with no injectivity requirement. -/
theorem image [SecondCountableTopology X] {Y : Type*} [MeasurableSpace Y] [StandardBorelSpace Y]
    {f : Y → X} {s : Set Y} (hs : MeasurableSet s) (hf : Measurable f) :
    NullMeasurableSet (f '' s) μ :=
  null (hs.analyticSet_image hf)

theorem projection [PolishSpace X] [BorelSpace X] {Y : Type*} [MeasurableSpace Y]
    [StandardBorelSpace Y] {s : Set (X × Y)} (hs : MeasurableSet s) :
    NullMeasurableSet (Prod.fst '' s) μ :=
  image hs measurable_fst

theorem exists_mem [PolishSpace X] [BorelSpace X] {Y : Type*} [MeasurableSpace Y]
    [StandardBorelSpace Y] {s : Set (X × Y)} (hs : MeasurableSet s) :
    NullMeasurableSet {x : X | ∃ y : Y, (x,y) ∈ s} μ := by
  have he : {x : X | ∃ y : Y, (x,y) ∈ s} = Prod.fst '' s := by
    ext x
    constructor
    · rintro ⟨y,hy⟩
      exact ⟨(x,y),hy,rfl⟩
    rintro ⟨⟨x',y⟩,hy,rfl⟩
    exact ⟨y,hy⟩
  rw [he]
  exact projection hs

end OracleCount.Penalised.Extreme.Fast.ScanAnalytic
