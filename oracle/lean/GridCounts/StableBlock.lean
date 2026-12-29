module
public import GridCounts.StableBlockShort
public import GridCounts.StableStripPath
public import GridCounts.StableStripLimit
public import GridCounts.StableEraseCover
import Mathlib.Tactic

/-! # Testing a block before a stretch without empty strips

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
For the first block count unused sites near the chord and in a wider
strip. The latter controls possible reverse moves. Test later blocks
only at disjoint offsets, so a shift in the first block leaves their
status unchanged.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


/-- The cap is a bound on the total bin count. The look-ahead uses J
blocks of length d. Each contact has n candidate shifts of step 3H. -/
structure BlockSpec where
  u : ℝ
  hu : 0 < u
  H : ℝ
  D : ℝ
  d : ℕ
  J : ℕ
  n : ℕ
  B : ℕ
  cap : ℝ

namespace BlockSpec

variable (P : BlockSpec)

def wide := ((3*P.n+1:ℕ):ℝ)*P.H

def points (h : ℝ) (W : ℝ → ℝ) (x : ℕ → ℝ) (i : ℕ) :=
  (Ico i (i+P.d)).biUnion fun v => stripPoints P.hu h W (x v) (x (v+1))

def clear (W : ℝ → ℝ) (x : ℕ → ℝ) (j i : ℕ) : Prop :=
  i+P.d ≤ j ∧ blockReady P.D P.d x i ∧ P.points P.H W x i = ∅

def later (W : ℝ → ℝ) (x : ℕ → ℝ) (j i : ℕ) : Prop :=
  ∀ v : ℕ, 0 < v → v ≤ P.J → ¬ P.clear W x j (i+v*P.d)

def level (W : ℝ → ℝ) (x : ℕ → ℝ) (j r : ℕ) :=
  (range j).filter fun i => i+P.d ≤ j ∧ (j:ℝ) ≤ P.cap ∧ blockReady P.D P.d x i ∧
    P.later W x j i ∧ (P.points P.wide W x i).card ≤ (3*P.n+1)*P.B ∧
    (P.points P.H W x i).card = r

def sites (W : ℝ → ℝ) (x : ℕ → ℝ) (j r : ℕ) (h : ℝ) :=
  (P.level W x j r).biUnion (P.points h W x)

def witness (k r : ℕ) (h z : ℝ) (W : ℝ → ℝ) : Prop :=
  ∃ x j, Route (latticeSites 0 P.u) 0 (P.u*k) x j ∧
    BestPath (latticeSites 0 P.u) (fee W id 0) x j ∧ z ∈ P.sites W x j r h

def event (k r : ℕ) (h z : ℝ) : Set (Path × Path) :=
  {p | P.witness k r h z (linePath p)}

def mass (k r : ℕ) (h : ℝ) :=
  ∑ z ∈ stableGrid k P.hu, lineLaw.real (P.event k r h z)

variable {P} {i j : ℕ} {h z : ℝ} {W : ℝ → ℝ} {x : ℕ → ℝ}

theorem points_mem (hz : z ∈ P.points h W x i) :
    ∃ v, i ≤ v ∧ v < i+P.d ∧ z ∈ latticeSites 0 P.u ∧ x v < z ∧ z < x (v+1) ∧
      |W z - splitChord W z (x v) (x (v+1))| ≤ h := by
  obtain ⟨v,hv,he⟩ := mem_biUnion.mp hz
  obtain ⟨hg,hh⟩ := mem_filter.mp he
  obtain ⟨hs,h₁,h₂⟩ := stripGrid_mem P.hu hg
  exact ⟨v,(mem_Ico.mp hv).1,(mem_Ico.mp hv).2,hs,by linarith [P.hu],
    by linarith [P.hu],hh⟩

theorem clear.hole (h : P.clear W x j i) (hd : 2 ≤ P.d) :
    stripHole P.u P.H P.D W x j i (i+P.d/2) (i+P.d) := by
  refine ⟨by omega,by omega,h.1,h.2.1.1,h.2.1.2,?_⟩
  intro v hv hb hs
  obtain ⟨_,_,z,hz,he⟩ := mem_filter.mp hs
  have hp : z ∈ P.points P.H W x i := mem_biUnion.mpr ⟨v,mem_Ico.mpr ⟨hv,hb⟩,
    mem_filter.mpr ⟨(sampleSites_finite _ _ _ P.hu).mem_toFinset.mpr hz,he⟩⟩
  rw [h.2.2] at hp
  exact notMem_empty _ hp

end BlockSpec
end OracleCount.GridCone
