module
public import Penalised.FastScanMix
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Tactic

/-! Extend equality on ordered interior observations to equality of
continuous path laws on the whole closed segment. -/

noncomputable section
@[expose] public section

namespace OracleCount.Penalised.Extreme.Fast.ScanExtend
open MeasureTheory Set ScanFDD ScanChain OracleCount.Penalised.Local

abbrev Segment (T : ℝ) := C(Icc (0:ℝ) T, ℝ)

def restrict (T : ℝ) (p : Local.Path) : Segment T := p.restrict (Icc 0 T)

theorem restrict_meas (T : ℝ) : Measurable (restrict T) :=
  ContinuousMap.measurable_iff_eval.mpr fun t => ContinuousMap.measurable_eval t.val

variable {T : ℝ}

private def grid (T : ℝ) : Set ℝ := range ((↑) : ℚ → ℝ) ∩ Ioo 0 T

private def position (T : ℝ) (t : grid T) : Icc (0:ℝ) T :=
  ⟨t.val,t.property.2.1.le,t.property.2.2.le⟩

private theorem position_dense (hT : 0 < T) : DenseRange (position T) := by
  intro x
  rw [closure_subtype]
  have h : Subtype.val '' range (position T) = grid T := by
    ext t
    constructor
    · rintro ⟨_,⟨s,rfl⟩,rfl⟩
      exact s.property
    · intro ht
      exact ⟨_,⟨⟨t,ht⟩,rfl⟩,rfl⟩
  rw [h]
  have hi : Ioo 0 T ⊆ closure (grid T) :=
    fun y hy => isOpen_Ioo.closure_inter ⟨Rat.denseRange_cast y,hy⟩
  have hc := closure_minimal hi isClosed_closure
  rw [closure_Ioo hT.ne] at hc
  exact hc x.property

private def sample (T : ℝ) (p : Segment T) (t : grid T) := p (position T t)

private theorem embedding (hT : 0 < T) : MeasurableEmbedding (sample T) := by
  have hc : (grid T).Countable := (countable_range ((↑) : ℚ → ℝ)).mono inter_subset_left
  let := hc.to_subtype
  apply Measurable.measurableEmbedding (measurable_pi_iff.mpr fun t =>
    ContinuousMap.measurable_eval (position T t))
  intro p q h
  exact DFunLike.coe_injective ((position_dense hT).equalizer p.continuous q.continuous h)

private def test (t : grid T) (B : Set ℝ) (hB : MeasurableSet B) : Test where
  time := t.val
  value := B.indicator (fun _ => (1:ℝ))
  meas := measurable_const.indicator hB
  range := fun x => by by_cases h : x ∈ B <;> simp [h]

open scoped Classical in
private theorem rectangle (s : Finset (grid T)) (B : grid T → Set ℝ)
    (hB : ∀ t, MeasurableSet (B t)) (A : ℝ) (hA : A < T)
    (hs : ∀ t ∈ s, A < t.val) :
    ∃ l : List Test, ordered l A T ∧ ∀ p : Local.Path,
      observe l p = if ∀ t ∈ s, p t.val ∈ B t then (1:ℝ) else 0 := by
  classical
  induction s using Finset.induction_on_min generalizing A with
  | empty => exact ⟨[],hA,fun p => by simp [observe]⟩
  | insert t s h ih =>
    obtain ⟨l,hl,he⟩ := ih t.val t.property.2.2 h
    refine ⟨test t (B t) (hB t)::l,⟨hs _ (Finset.mem_insert_self _ _),hl⟩,fun p => ?_⟩
    rw [observe,he]
    by_cases ht : p t.val ∈ B t <;> simp [test,ht]

private theorem event_mass (hT : 0 < T) (s : Finset (grid T)) (B : grid T → Set ℝ)
    (hB : ∀ t, MeasurableSet (B t)) :
    ∃ l : List Test, ordered l 0 T ∧ ∀ μ : Measure Local.Path,
      ((μ.map (restrict T)).map (sample T)) ((s : Set (grid T)).pi B) =
        ∫⁻ p, ENNReal.ofReal (observe l p) ∂μ := by
  classical
  obtain ⟨l,hl,he⟩ := rectangle s B hB 0 hT (fun t _ => t.property.2.1)
  refine ⟨l,hl,fun μ => ?_⟩
  have hm := (embedding hT).measurable
  have hs := MeasurableSet.pi s.countable_toSet (fun t _ => hB t)
  have hc := hm.comp (restrict_meas T)
  rw [Measure.map_map hm (restrict_meas T),Measure.map_apply hc hs,
    ← lintegral_indicator_one (hc hs)]
  refine lintegral_congr fun p => ?_
  have eq : p ∈ (sample T ∘ restrict T) ⁻¹' (s : Set (grid T)).pi B ↔
      ∀ t ∈ s, p t.val ∈ B t := Iff.rfl
  rw [he]
  by_cases h : ∀ t ∈ s, p t.val ∈ B t
  · rw [indicator_of_mem (eq.mpr h),ite_eq_left h,ENNReal.ofReal_one,Pi.one_apply]
  rw [indicator_of_notMem (mt eq.mp h),ite_eq_right h,ENNReal.ofReal_zero]

/-- Interior rectangles suffice because continuous paths on a closed
interval are determined even at the endpoints by dense interior values. -/
theorem path_law (hT : 0 < T) {μ ν : Measure Local.Path}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ l : List Test, ordered l 0 T →
      (∫⁻ p, ENNReal.ofReal (observe l p) ∂μ) =
      ∫⁻ p, ENNReal.ofReal (observe l p) ∂ν) :
    μ.map (restrict T) = ν.map (restrict T) := by
  apply (embedding hT).map_injective
  refine ext_of_generate_finite _ generateFrom_squareCylinders.symm
    (isPiSystem_squareCylinders (fun _ => MeasurableSpace.isPiSystem_measurableSet)
      (by simp)) ?_ ?_
  · rintro _ ⟨s,B,hB,rfl⟩
    obtain ⟨l,hl,hμ⟩ := event_mass hT s B (fun t => hB t (mem_univ t))
    rw [hμ,hμ,h l hl]
  have hm := (embedding hT).measurable
  simp only [Measure.map_apply hm MeasurableSet.univ,preimage_univ,
    Measure.map_apply (restrict_meas T) MeasurableSet.univ,measure_univ]

end OracleCount.Penalised.Extreme.Fast.ScanExtend
