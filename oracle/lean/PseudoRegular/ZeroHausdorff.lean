module

public import PseudoRegular.BrownianCrossing
public import PseudoRegular.LastZeroEvent
public import Mathlib.Topology.MetricSpace.Closeds
import Mathlib.Tactic

/-!
# The random compact zero set

The Vietoris topology on compact sets agrees with the Hausdorff extended
metric topology. The empty set is isolated. Closed-set hits of a random
zero set are closed events in path space via compactness of the time
interval. At paths crossing through every zero, open-set hits persist too.
-/

open MeasureTheory ProbabilityTheory Set Filter TopologicalSpace
open scoped NNReal Topology
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

local notation "I" => unitInterval
local notation "Path" => C(I, ℝ)

scoped instance : MeasurableSpace (Compacts ℝ) := borel _
scoped instance : BorelSpace (Compacts ℝ) := ⟨rfl⟩

/-- The zero times of a continuous path as a set of real numbers. -/
def pathZeros (X : Path) : Set ℝ := zeroTimes X

theorem pathZeros_isCompact (X : Path) : IsCompact (pathZeros X) :=
  (isClosed_eq X.continuous (continuous_const (y := (0:ℝ)))).isCompact.image continuous_subtypeVal

theorem pathZeros_subset (X : Path) : pathZeros X ⊆ Icc 0 1 := by
  rintro _ ⟨t,_,rfl⟩
  exact t.property

def pathZerosK (X : Path) : Compacts ℝ := ⟨pathZeros X,pathZeros_isCompact X⟩

@[simp] theorem coe_pathZerosK (X : Path) : (pathZerosK X : Set ℝ) = pathZeros X := rfl

def pathZerosOnK (a b : ℝ) (X : Path) : Compacts ℝ :=
  ⟨pathZeros X ∩ Icc a b,(pathZeros_isCompact X).inter_right isClosed_Icc⟩

@[simp] theorem coe_pathZerosOnK (a b : ℝ) (X : Path) :
    (pathZerosOnK a b X : Set ℝ) = pathZeros X ∩ Icc a b := rfl

/-- A compact-valued map whose hits on closed sets have closed inverse
images is measurable for the Vietoris Borel structure. -/
theorem measurable_compacts_of_closed_hits {Y : Type*} [TopologicalSpace Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y] {F : Y → Compacts ℝ}
    (hh : ∀ U : Set ℝ, IsClosed U → IsClosed {y | ((F y : Set ℝ) ∩ U).Nonempty}) :
    Measurable F := by
  have hop (V : Set ℝ) (hV : IsOpen V) : MeasurableSet {y | ((F y : Set ℝ) ∩ V).Nonempty} := by
    obtain ⟨K,hK,_,hV',_⟩ := hV.exists_iUnion_isClosed
    rw [← hV']
    have he : {y | ((F y : Set ℝ) ∩ ⋃ n, K n).Nonempty} =
        ⋃ n, {y | ((F y : Set ℝ) ∩ K n).Nonempty} := by
      ext y
      simp only [mem_ofPred_eq,inter_iUnion,nonempty_iUnion,mem_iUnion]
    rw [he]
    exact MeasurableSet.iUnion fun n => (hh _ (hK n)).measurableSet
  change @Measurable _ _ _ (borel (Compacts ℝ)) F
  rw [Compacts.isTopologicalBasis.borel_eq_generateFrom]
  apply measurable_generateFrom
  rintro _ ⟨u,⟨hu,ho⟩,rfl⟩
  rw [preimage_ofPred_eq]
  simp only [ofPred_and,ofPred_forall]
  refine MeasurableSet.inter ?_ (hu.measurableSet_biInter fun V hV => hop V (ho V hV))
  have hv := isOpen_sUnion ho
  simpa only [inter_compl_nonempty_iff,compl_ofPred,not_not] using
    (hh _ hv.isClosed_compl).measurableSet.compl

theorem pathZerosOnK_closed_hits {U : Set ℝ} (hU : IsClosed U) :
    IsClosed {p : (ℝ × ℝ) × Path |
      ((pathZerosOnK p.1.1 p.1.2 p.2 : Set ℝ) ∩ U).Nonempty} := by
  let S := {p : ((ℝ × ℝ) × Path) × I | p.1.2 p.2 = 0 ∧
    p.1.1.1 ≤ p.2.val ∧ p.2.val ≤ p.1.1.2 ∧ p.2.val ∈ U}
  have hs : IsClosed S := by
    simp only [S,ofPred_and]
    exact (isClosed_eq (by fun_prop) continuous_const).inter
        ((isClosed_le (by fun_prop) (by fun_prop)).inter
          ((isClosed_le (by fun_prop) (by fun_prop)).inter (hU.preimage (by fun_prop))))
  have he : {p : (ℝ × ℝ) × Path |
      ((pathZerosOnK p.1.1 p.1.2 p.2 : Set ℝ) ∩ U).Nonempty} = Prod.fst '' S := by
    ext p
    constructor
    · rintro ⟨t,⟨⟨u,hu,rfl⟩,hl,hr⟩,ht⟩
      exact ⟨(p,u),⟨hu,hl,hr,ht⟩,rfl⟩
    · rintro ⟨⟨p,u⟩,⟨hu,hl,hr,ht⟩,rfl⟩
      exact ⟨u.val,⟨⟨u,hu,rfl⟩,hl,hr⟩,ht⟩
  rw [he]
  exact isClosedMap_fst_of_compactSpace S hs

/-- Joint measurability of the zero set restricted to moving endpoints. -/
theorem pathZerosOnK_meas :
    Measurable (fun p : (ℝ × ℝ) × Path => pathZerosOnK p.1.1 p.1.2 p.2) :=
  measurable_compacts_of_closed_hits fun _ hU => pathZerosOnK_closed_hits hU

theorem pathZerosOnK_unit (X : Path) : pathZerosOnK 0 1 X = pathZerosK X :=
  SetLike.coe_injective (inter_eq_left.mpr (pathZeros_subset X))

theorem pathZerosK_meas : Measurable pathZerosK := by
  have hm := pathZerosOnK_meas.comp
    (show Measurable (fun X : Path => (((0:ℝ),(1:ℝ)),X)) by fun_prop)
  simpa only [Function.comp_def,pathZerosOnK_unit] using hm

theorem pathZeros_closed_hits {U : Set ℝ} (hU : IsClosed U) :
    IsClosed {X : Path | (pathZeros X ∩ U).Nonempty} := by
  have hm := (pathZerosOnK_closed_hits hU).preimage
    (show Continuous (fun X : Path => (((0:ℝ),(1:ℝ)),X)) by fun_prop)
  simpa only [preimage_ofPred_eq,pathZerosOnK_unit,coe_pathZerosK] using hm

theorem pathZeros_open_subsets {U : Set ℝ} (hU : IsOpen U) :
    IsOpen {X : Path | pathZeros X ⊆ U} := by
  simpa only [inter_compl_nonempty_iff,compl_ofPred,not_not] using
    (pathZeros_closed_hits hU.isClosed_compl).isOpen_compl

/-- Hitting an open neighborhood of a zero persists under perturbations
because the signs of the two witnesses are strict. -/
theorem pathZeros_eventually_hit {X : Path}
    (hc : ∀ t : I, X t = 0 → ∀ ε : ℝ, 0 < ε →
      (∃ u : I, |u.val - t.val| < ε ∧ X u < 0) ∧
      ∃ v : I, |v.val - t.val| < ε ∧ 0 < X v)
    {U : Set ℝ} (ho : IsOpen U) (hh : (pathZeros X ∩ U).Nonempty) :
    ∀ᶠ Y in 𝓝 X, (pathZeros Y ∩ U).Nonempty := by
  obtain ⟨_,⟨t,ht,rfl⟩,hU⟩ := hh
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp ho _ hU
  obtain ⟨⟨u,hu,hu'⟩,v,hv,hv'⟩ := hc t ht ε hε
  have hl : ∀ᶠ Y in 𝓝 X, Y u < 0 :=
    (show Continuous (fun Y : Path => Y u) by fun_prop).continuousAt.eventually
      (gt_mem_nhds hu')
  have hr : ∀ᶠ Y in 𝓝 X, 0 < Y v :=
    (show Continuous (fun Y : Path => Y v) by fun_prop).continuousAt.eventually
      (lt_mem_nhds hv')
  filter_upwards [hl,hr] with Y hyu hyv
  obtain ⟨w,hw,hw'⟩ := intermediate_value_uIcc (a := u) (b := v) Y.continuous.continuousOn
    (show (0:ℝ) ∈ uIcc (Y u) (Y v) from
      ⟨(min_le_left _ _).trans hyu.le,hyv.le.trans (le_max_right _ _)⟩)
  refine ⟨w.val,⟨w,hw',rfl⟩,hball ?_⟩
  rw [Metric.mem_ball,Real.dist_eq,abs_lt]
  rw [abs_lt] at hu hv
  rcases mem_uIcc.mp hw with ⟨h1,h2⟩|⟨h1,h2⟩
  · change u.val ≤ w.val at h1
    change w.val ≤ v.val at h2
    constructor <;> linarith
  change v.val ≤ w.val at h1
  change w.val ≤ u.val at h2
  constructor <;> linarith

theorem pathZerosK_continuousAt {X : Path}
    (hc : ∀ t : I, X t = 0 → ∀ ε : ℝ, 0 < ε →
      (∃ u : I, |u.val - t.val| < ε ∧ X u < 0) ∧
      ∃ v : I, |v.val - t.val| < ε ∧ 0 < X v) :
    ContinuousAt pathZerosK X := by
  intro S hS
  obtain ⟨_,⟨u,⟨hu,ho⟩,rfl⟩,⟨hl,hr⟩,hsub⟩ :=
    Compacts.isTopologicalBasis.mem_nhds_iff.mp hS
  have h1 : ∀ᶠ Y in 𝓝 X, pathZeros Y ⊆ ⋃₀ u :=
    (pathZeros_open_subsets (isOpen_sUnion ho)).eventually_mem hl
  have h2 : ∀ᶠ Y in 𝓝 X, ∀ V ∈ u, (pathZeros Y ∩ V).Nonempty :=
    hu.eventually_all.mpr fun V hV => pathZeros_eventually_hit hc (ho V hV) (hr V hV)
  change ∀ᶠ Y in 𝓝 X, pathZerosK Y ∈ S
  filter_upwards [h1,h2] with Y hY hY' using hsub ⟨hY,hY'⟩

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}

/-- For a deterministic level, the compact zero set varies continuously
under arbitrary small uniform perturbations at almost every Brownian path. -/
theorem brownian_pathZerosK_continuousAt (h : IsBrownianReal W P) (c : ℝ) :
    ∀ᵐ ω ∂P, ContinuousAt pathZerosK
      (windowMk h 0 1 ω - ContinuousMap.const I c) := by
  filter_upwards [brownian_crossing h c] with ω hw
  apply pathZerosK_continuousAt
  intro t ht ε hε
  change windowMk h 0 1 ω t - c = 0 at ht
  obtain ⟨⟨u,hu,hlt⟩,v,hv,hgt⟩ := hw.2 t (sub_eq_zero.mp ht) ε hε
  exact ⟨⟨u,hu,sub_neg.mpr hlt⟩,v,hv,sub_pos.mpr hgt⟩

end OracleCount.PseudoRegular
