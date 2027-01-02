module
public import Penalised.FastScanExtend
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Tactic

/-! A measurable extractor of the terminal height, minimum height and
first minimizing time. The last minimizing time detects ties. -/

noncomputable section
@[expose] public section

namespace OracleCount.Penalised.Extreme.Fast.ScanArgmin
open MeasureTheory Set ScanExtend

variable {T z : ℝ}

def level (p : Segment T) := sInf (p '' univ)

theorem level_continuous (T : ℝ) : Continuous (level (T := T)) :=
  isCompact_univ.continuous_sInf (f := fun p : Segment T => fun t => p t) (by fun_prop)

def times (p : Segment T) : Set ℝ := Subtype.val '' {t | p t = level p}

theorem times_compact (p : Segment T) : IsCompact (times p) :=
  (isClosed_eq p.continuous continuous_const).isCompact.image continuous_subtypeVal

theorem times_nonempty (hT : 0 < T) (p : Segment T) : (times p).Nonempty := by
  have h : (p '' univ).Nonempty := ⟨_,⟨⟨0,le_rfl,hT.le⟩,mem_univ _,rfl⟩⟩
  obtain ⟨t,_,ht⟩ := (isCompact_univ.image p.continuous).sInf_mem h
  exact ⟨t.val,t,ht,rfl⟩

theorem times_hit_closed {s : Set ℝ} (hs : IsClosed s) (T : ℝ) :
    IsClosed {p : Segment T | ∃ t ∈ times p, t ∈ s} := by
  let E := {q : Segment T × Icc (0:ℝ) T | q.1 q.2 = level q.1} ∩
    {q : Segment T × Icc (0:ℝ) T | q.2.val ∈ s}
  have he : IsClosed E := (isClosed_eq (by fun_prop)
    ((level_continuous T).comp continuous_fst)).inter
      (hs.preimage (continuous_subtypeVal.comp continuous_snd))
  have eq : {p : Segment T | ∃ t ∈ times p, t ∈ s} = Prod.fst '' E := by
    ext p
    constructor
    · rintro ⟨_,⟨t,ht,rfl⟩,hs'⟩
      exact ⟨(p,t),⟨ht,hs'⟩,rfl⟩
    · rintro ⟨⟨p,t⟩,⟨ht,hs'⟩,rfl⟩
      exact ⟨t.val,⟨t,ht,rfl⟩,hs'⟩
  rw [eq]
  exact isClosedMap_fst_of_compactSpace _ he

def earliest (p : Segment T) := sInf (times p)
def latest (p : Segment T) := sSup (times p)

theorem earliest_mem (hT : 0 < T) (p : Segment T) : earliest p ∈ times p :=
  (times_compact p).sInf_mem (times_nonempty hT p)

theorem latest_mem (hT : 0 < T) (p : Segment T) : latest p ∈ times p :=
  (times_compact p).sSup_mem (times_nonempty hT p)

theorem earliest_meas (hT : 0 < T) : Measurable (earliest (T := T)) := by
  refine measurable_of_Iic fun x => ?_
  have he : earliest ⁻¹' Iic x = {p : Segment T | ∃ t ∈ times p, t ∈ Iic x} := by
    ext p
    constructor
    · exact fun h => ⟨_,earliest_mem hT p,h⟩
    rintro ⟨t,ht,h⟩
    exact (csInf_le (times_compact p).bddBelow ht).trans h
  rw [he]
  exact (times_hit_closed isClosed_Iic T).measurableSet

theorem latest_meas (hT : 0 < T) : Measurable (latest (T := T)) := by
  refine measurable_of_Ici fun x => ?_
  have he : latest ⁻¹' Ici x = {p : Segment T | ∃ t ∈ times p, t ∈ Ici x} := by
    ext p
    constructor
    · exact fun h => ⟨_,latest_mem hT p,h⟩
    rintro ⟨t,ht,h⟩
    exact le_trans h (le_csSup (times_compact p).bddAbove ht)
  rw [he]
  exact (times_hit_closed isClosed_Ici T).measurableSet

def unique (T : ℝ) : Set (Segment T) := {p | earliest p = latest p}

theorem unique_meas (hT : 0 < T) : MeasurableSet (unique T) :=
  measurableSet_eq_fun (earliest_meas hT) (latest_meas hT)

def mark (hT : 0 < T) (p : Segment T) : ℝ × ℝ × ℝ :=
  (p ⟨T,hT.le,le_rfl⟩,level p,earliest p)

theorem mark_meas (hT : 0 < T) : Measurable (mark hT) :=
  (ContinuousMap.measurable_eval _).prodMk
    ((level_continuous T).measurable.prodMk (earliest_meas hT))


theorem level_eq (p : Local.Path) (hz : z ∈ Icc 0 T) (hm : IsMinOn p (Icc 0 T) z) :
    level (restrict T p) = p z := by
  refine IsLeast.csInf_eq (s := restrict T p '' univ) ⟨⟨⟨z,hz⟩,mem_univ _,rfl⟩,?_⟩
  rintro _ ⟨t,_,rfl⟩
  exact isMinOn_iff.mp hm _ t.property

theorem times_iff (p : Local.Path) :
    z ∈ times (restrict T p) ↔ z ∈ Icc 0 T ∧ IsMinOn p (Icc 0 T) z := by
  constructor
  · rintro ⟨t,ht,rfl⟩
    have he : p t.val = level (restrict T p) := ht
    refine ⟨t.property,isMinOn_iff.mpr fun x hx => ?_⟩
    rw [he]
    exact csInf_le (isCompact_univ.image (restrict T p).continuous).bddBelow
      ⟨⟨x,hx⟩,mem_univ _,rfl⟩
  rintro ⟨hz,hm⟩
  exact ⟨⟨z,hz⟩,(level_eq p hz hm).symm,rfl⟩

theorem unique_iff (hT : 0 < T) (p : Local.Path) :
    restrict T p ∈ unique T ↔ ∀ u ∈ Icc 0 T, ∀ v ∈ Icc 0 T,
      IsMinOn p (Icc 0 T) u → IsMinOn p (Icc 0 T) v → u = v := by
  constructor
  · intro h u hu v hv hm hn
    have eq (t : ℝ) (ht : t ∈ times (restrict T p)) : earliest (restrict T p) = t := by
      refine le_antisymm (csInf_le (times_compact _).bddBelow ht) ?_
      rw [show earliest (restrict T p) = latest (restrict T p) from h]
      exact le_csSup (times_compact _).bddAbove ht
    exact (eq u ((times_iff p).mpr ⟨hu,hm⟩)).symm.trans (eq v ((times_iff p).mpr ⟨hv,hn⟩))
  intro h
  obtain ⟨hu,hm⟩ := (times_iff p).mp (earliest_mem hT _)
  obtain ⟨hv,hn⟩ := (times_iff p).mp (latest_mem hT _)
  exact h _ hu _ hv hm hn

theorem mark_eq (hT : 0 < T) (p : Local.Path) {z : ℝ} (hz : z ∈ Icc 0 T)
    (hm : IsMinOn p (Icc 0 T) z)
    (hu : ∀ u ∈ Icc 0 T, ∀ v ∈ Icc 0 T,
      IsMinOn p (Icc 0 T) u → IsMinOn p (Icc 0 T) v → u = v) :
    mark hT (restrict T p) = (p T,p z,z) := by
  obtain ⟨he,hn⟩ := (times_iff p).mp (earliest_mem hT _)
  rw [mark,level_eq p hz hm,hu _ he _ hz hn hm]
  rfl

end OracleCount.Penalised.Extreme.Fast.ScanArgmin
