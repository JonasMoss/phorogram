module
public import GridCounts.StableSideSites
public import GridCounts.StableSlope
import Mathlib.Tactic

/-! # Testing the preceding marked chords on a centered path

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
A mark at i tests bin i+1. The first bin supplies the initial
slope. All previous tests are functions of the centered trace.
-/

open Real Set MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


variable {u b c s h : ℝ} {m : ℕ} {x : ℕ → ℝ}

abbrev BinTest := (ℝ → ℝ) → ℝ → ℝ → Prop

/-- A test on one bin whose conditional probability is at most a.
It is measurable on the trace and invariant under recentering. -/
structure SideRule (a : ℝ) (Q : BinTest) : Prop where
  measurable : ∀ b c, MeasurableSet {W | Q W b c}
  trace : ∀ {l r b c}, b ∈ Icc l r → c ∈ Icc l r → ∀ p,
    Q (slopeTrace l r p) b c ↔ Q (linePath p) b c
  bound : ∀ {l b c}, l ≤ b → b < c → ∀ E : Set ((ℝ → ℝ) × ℝ), MeasurableSet E →
    lineLaw.real {p | (slopeTrace l b p,linePath p c-linePath p b) ∈ E ∧ Q (linePath p) b c} ≤
      lineLaw.real {p | (slopeTrace l b p,linePath p c-linePath p b) ∈ E} * a

variable {Q : BinTest} {a : ℝ}

def sidePrefix (Q : BinTest) (x D : ℕ → ℝ) (P : Finset ℕ) (m : ℕ) :=
  {W : ℝ → ℝ | ∀ i < m, |edgeTurn W (x i) (x (i+1)) (x (i+2))| ≤ D i ∧
    (i ∈ P → Q W (x (i+1)) (x (i+2)))}

theorem measurableSet_sidePrefix (hq : SideRule a Q) (x D : ℕ → ℝ) (P : Finset ℕ) (m : ℕ) :
    MeasurableSet (sidePrefix Q x D P m) := by
  unfold sidePrefix
  rw [ofPred_forall]
  refine MeasurableSet.iInter fun i => MeasurableSet.imp (MeasurableSet.const _) ?_
  rw [ofPred_and]
  refine MeasurableSet.inter ?_ (MeasurableSet.imp (MeasurableSet.const _)
    (hq.measurable _ _))
  unfold edgeTurn edgeSlope
  exact measurableSet_le (by fun_prop) measurable_const

theorem sideContact_trace {a d : ℝ} (hu : 0 < u) (hb : b ∈ Icc a d) (hc : c ∈ Icc a d)
    (p : Path × Path) :
    sideContact u s h (slopeTrace a d p) b c ↔ sideContact u s h (linePath p) b c := by
  unfold sideContact
  refine and_congr_right fun _ => exists_congr fun z => and_congr_right fun hz => ?_
  have h : z ∈ Icc a d := by
    obtain ⟨_,h₁,h₂⟩ := hz
    exact ⟨by linarith [hb.1],by linarith [hc.2]⟩
  have ht (v) (hv : v ∈ Icc a d) : slopeTrace a d p v = linePath p v - linePath p a :=
    by simp [slopeTrace,max_eq_right hv.1,min_eq_right hv.2]
  rw [splitChord,ht _ h,ht _ hb,ht _ hc,splitChord,sub_sub_sub_cancel_right]
  ring_nf

theorem sidePrefix_trace (hq : SideRule a Q) (D : ℕ → ℝ) (P : Finset ℕ)
    (hs : ∀ i ≤ m+1, x i ∈ Icc (x 0) (x (m+1))) :
    (slopeTrace (x 0) (x (m+1))) ⁻¹' sidePrefix Q x D P m =
      {p | linePath p ∈ sidePrefix Q x D P m} := by
  ext p
  simp only [mem_preimage,sidePrefix,mem_ofPred_eq]
  refine forall_congr' fun i => forall_congr' fun hi => ?_
  rw [edgeTurn,edgeTurn,slopeTrace_edge (hs (i+1) (by omega)) (hs (i+2) (by omega)),
    slopeTrace_edge (hs i (by omega)) (hs (i+1) (by omega)),
    hq.trace (hs (i+1) (by omega)) (hs (i+2) (by omega))]

theorem sideContact_rule {t B : ℝ} (ht : 0 < t) (hu : 0 < u) (hut : u*t^5 = 1)
    (ha : 0 < a) (hB : 0 < B) : SideRule a (sideContact u (B/t^2) (a/(8*√B)/t^4)) :=
  ⟨fun _ _ => measurableSet_sideContact hu _ _ _ _,
    fun hb hc => sideContact_trace hu hb hc,
    fun hl hbc => side_contact_bound ht hu hut ha hB hl hbc⟩

end OracleCount.GridCone
