module

public import PseudoRegular.SkeletonChain
public import Mathlib.Probability.Martingale.Convergence
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Tactic

/-! # The increasing skeleton filtration -/
open MeasureTheory ProbabilityTheory Filter Set TopologicalSpace
open scoped NNReal Topology
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

local notation "Path" => C(unitInterval, ℝ)
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
variable {ι : Type*} {Y : Ω → Path}

/-- Each shifted lattice is restricted to its own window. Outside all windows
a fixed countable dense sequence suffices, together with the endpoints. -/
def skeletonTimes (U : ι → Set ℝ) (b : ι → Bool) (j : ℕ) : Set unitInterval :=
  {u | u = 0 ∨ u = 1 ∨ (u ∈ range (denseSeq unitInterval) ∧ ∀ i, u.val ∉ U i) ∨
    ∃ i k, u.val ∈ U i ∧ u.val = skeletonPoint j (b i) k}

theorem skeletonTimes_countable [Countable ι] (U : ι → Set ℝ) (b : ι → Bool) (j : ℕ) :
    (skeletonTimes U b j).Countable := by
  have h := (countable_range (fun p : ι × ℤ => skeletonPoint j (b p.1) p.2)).preimage
    (Subtype.val_injective : Function.Injective (Subtype.val : unitInterval → ℝ))
  refine (((countable_range (denseSeq unitInterval)).union h).insert 1 |>.insert 0).mono ?_
  rintro u (hu|hu|⟨hu,_⟩|⟨i,k,_,hu⟩)
  · exact Or.inl hu
  · exact Or.inr (Or.inl hu)
  · exact Or.inr (Or.inr (Or.inl hu))
  exact Or.inr (Or.inr (Or.inr ⟨(i,k),hu.symm⟩))

theorem skeletonTimes_mono (U : ι → Set ℝ) (b : ι → Bool) :
    Monotone (skeletonTimes U b) := by
  apply monotone_nat_of_le_succ
  intro j
  rintro u (hu|hu|hu|⟨i,k,hi,he⟩)
  · exact Or.inl hu
  · exact Or.inr (Or.inl hu)
  · exact Or.inr (Or.inr (Or.inl hu))
  exact Or.inr (Or.inr (Or.inr ⟨i,4*k,hi,he.trans (skeletonPoint_nested j _ _)⟩))

theorem skeletonTimes_dense {U : ι → Set ℝ} (hu : ∀ i, IsOpen (U i)) (b : ι → Bool) :
    Dense (⋃ j, skeletonTimes U b j) := by
  suffices range (denseSeq unitInterval) ⊆ closure (⋃ j, skeletonTimes U b j) from
    fun x => closure_minimal this isClosed_closure (denseRange_denseSeq unitInterval x)
  intro u hm
  by_cases h0 : u = 0
  · exact subset_closure (mem_iUnion.mpr ⟨0,Or.inl h0⟩)
  by_cases h1 : u = 1
  · exact subset_closure (mem_iUnion.mpr ⟨0,Or.inr (Or.inl h1)⟩)
  by_cases he : ∀ i, u.val ∉ U i
  · exact subset_closure (mem_iUnion.mpr ⟨0,Or.inr (Or.inr (Or.inl ⟨hm,he⟩))⟩)
  push Not at he
  obtain ⟨i,hi⟩ := he
  have hv : u.val ∈ Ioo (0:ℝ) 1 := by
    exact ⟨lt_of_le_of_ne u.property.1 (fun h => h0 (Subtype.ext h.symm)),
           lt_of_le_of_ne u.property.2 (fun h => h1 (Subtype.ext h))⟩
  obtain ⟨δ,hd,hδ⟩ := Metric.isOpen_iff.mp ((hu i).inter isOpen_Ioo) _ ⟨hi,hv⟩
  rw [Metric.mem_closure_iff]
  intro ε he
  obtain ⟨j,hj⟩ := (skeletonWidth_small.eventually_lt_const (lt_min hd he)).exists
  have hw := skeletonWidth_pos j
  let k := ⌊(u.val - skeletonShift (b i))/skeletonWidth j⌋
  let y := skeletonPoint j (b i) k
  have ht : |u.val-y| < min δ ε := by
    have h2 := (le_div_iff₀ hw).mp (Int.floor_le ((u.val-skeletonShift (b i))/skeletonWidth j))
    have h3 := (div_lt_iff₀ hw).mp (Int.lt_floor_add_one
      ((u.val-skeletonShift (b i))/skeletonWidth j))
    unfold y skeletonPoint k
    rw [abs_lt]
    constructor <;> linarith
  have hy := hδ (show y ∈ Metric.ball u.val δ by
    rw [Metric.mem_ball,Real.dist_eq,abs_sub_comm]; exact (lt_min_iff.mp ht).1)
  exact ⟨⟨y,Ioo_subset_Icc_self hy.2⟩,
    mem_iUnion.mpr ⟨j,Or.inr (Or.inr (Or.inr ⟨i,k,hy.1,rfl⟩))⟩,
    by change dist u.val y < ε; rw [Real.dist_eq]; exact (lt_min_iff.mp ht).2⟩

/-- The data available at level j. -/
def skeletonValues (Y : Ω → Path) (U : ι → Set ℝ) (b : ι → Bool) (j : ℕ)
    (ω : Ω) (u : skeletonTimes U b j) : ℝ := Y ω u.val

theorem skeletonValues_meas (hy : Measurable Y) (U : ι → Set ℝ) (b : ι → Bool) (j : ℕ) :
    Measurable (skeletonValues Y U b j) :=
  Measurable.of_eval fun u => (ContinuousMap.measurable_eval u.val).comp hy

def skeletonFilter (hy : Measurable Y) (U : ι → Set ℝ) (b : ι → Bool) : Filtration ℕ m where
  seq j := MeasurableSpace.comap (skeletonValues Y U b j) inferInstance
  le' j := (skeletonValues_meas hy U b j).comap_le
  mono' := by
    intro j k hjk
    let r := fun (x : skeletonTimes U b k → ℝ) (u : skeletonTimes U b j) =>
      x ⟨u.val,skeletonTimes_mono U b hjk u.property⟩
    have hr : Measurable r := Measurable.of_eval fun _ => measurable_pi_apply _
    exact (hr.comp (measurable_iff_comap_le.mpr
      (le_refl (MeasurableSpace.comap (skeletonValues Y U b k) inferInstance)))).comap_le

theorem skeletonFilter_eval (hy : Measurable Y) {U : ι → Set ℝ} {b : ι → Bool}
    {j : ℕ} {u : unitInterval} (hu : u ∈ skeletonTimes U b j) :
    Measurable[skeletonFilter hy U b j] (fun ω => Y ω u) :=
  (measurable_pi_apply (⟨u,hu⟩ : skeletonTimes U b j)).comp
    (measurable_iff_comap_le.mpr (le_refl (MeasurableSpace.comap (skeletonValues Y U b j)
      inferInstance)))

theorem skeletonFilter_limit (hy : Measurable Y) {U : ι → Set ℝ}
    (hu : ∀ i, IsOpen (U i)) (b : ι → Bool) :
    Measurable[⨆ j, skeletonFilter hy U b j] Y := by
  let m' := ⨆ j, skeletonFilter hy U b j
  let S := {u : unitInterval | Measurable[m'] (fun ω => Y ω u)}
  have hc : IsClosed S := by
    apply IsSeqClosed.isClosed
    intro v x hv hx
    refine measurable_of_tendsto_metrizable (f := fun n ω => Y ω (v n)) hv ?_
    exact tendsto_pi_nhds.mpr fun ω => ((Y ω).continuous.tendsto x).comp hx
  have hs : (⋃ j, skeletonTimes U b j) ⊆ S := by
    intro u hu
    obtain ⟨j,hj⟩ := mem_iUnion.mp hu
    exact (skeletonFilter_eval (m := m) hy hj).mono (le_iSup (fun j => skeletonFilter (m := m) hy U b j) j) le_rfl
  exact ContinuousMap.measurable_iff_eval.mpr fun u =>
    closure_minimal hs hc (skeletonTimes_dense hu b u)

theorem skeletonFilter_generated (hy : Measurable Y) {U : ι → Set ℝ}
    (hu : ∀ i, IsOpen (U i)) (b : ι → Bool) :
    (⨆ j, skeletonFilter hy U b j) = MeasurableSpace.comap Y inferInstance := by
  refine le_antisymm (iSup_le fun j => ?_) (skeletonFilter_limit hy hu b).comap_le
  let m' := MeasurableSpace.comap Y inferInstance
  have hy' : Measurable[m'] Y := Measurable.of_comap_le le_rfl
  exact (skeletonValues_meas hy' U b j).comap_le

theorem skeletonFilter_converges [IsFiniteMeasure P] (hy : Measurable Y)
    {U : ι → Set ℝ} (hu : ∀ i, IsOpen (U i)) (b : ι → Bool)
    {E : Set Path} (he : MeasurableSet E) :
    ∀ᵐ ω ∂P, Tendsto (fun j => P[(Y ⁻¹' E).indicator (fun _ => (1:ℝ)) |
      skeletonFilter hy U b j] ω) atTop (𝓝 ((Y ⁻¹' E).indicator (fun _ => (1:ℝ)) ω)) := by
  refine ((integrable_const _).indicator (hy he)).tendsto_ae_condExp ?_
  have hs : MeasurableSet[⨆ j, skeletonFilter hy U b j] (Y ⁻¹' E) :=
    skeletonFilter_limit hy hu b he
  exact stronglyMeasurable_const.indicator hs

end OracleCount.PseudoRegular
