module
public import GridCounts.ConeSampleSites
public import GridCounts.ConeEmpiricalTrial
public import GridCounts.ConeRecords
import Mathlib.Tactic

/-! # Disjoint sampled trials with a common count record

For oracle/notes/ratio-one-general.md, §3, Lemma 1. A block has its own
physical unit h, origin x and normalized lattice. Its full grid extends
throughout [A,B]. Only the local part is used for independence.
-/

open Set MeasureTheory ProbabilityTheory Real Filter
open scoped NNReal Topology
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

structure SampleBlock (A B : ℝ) where
  x : ℝ
  h : ℝ
  a : ℝ
  u : ℝ
  pos : 0 < h
  mesh : 0 < u
  fine : u ≤ 1/10^11
  support : 0 ≤ A ∧ B ≤ 1
  left : A ≤ x+h*(-256)
  right : x+h*257 ≤ B

namespace SampleBlock
variable {A B : ℝ} (v : SampleBlock A B)

def loc (z : ℝ) := v.x+v.h*z
def grid := latticeSites v.a v.u ∩ Icc ((A-v.x)/v.h) ((B-v.x)/v.h)
def cuts := latticeGrid v.a v.u
def size := latticeSize v.a v.u
def region (R : ℝ) := Ioc (v.loc (-256-R)) (v.loc (257+R))

theorem mono : Monotone v.loc := fun _ _ h =>
  add_le_add_right (mul_le_mul_of_nonneg_left h v.pos.le) _

theorem origin : v.x ∈ Icc A B := by
  have := v.pos
  constructor <;> linarith [v.left,v.right]

theorem range_mem (z) (hz : z ∈ v.grid) : v.loc z ∈ Icc A B := by
  unfold loc
  constructor <;> linarith [(div_le_iff₀ v.pos).mp hz.2.1,(le_div_iff₀ v.pos).mp hz.2.2]

theorem in_support (z) (hz : z ∈ v.grid) : v.loc z ∈ Icc 0 1 :=
  Icc_subset_Icc v.support.1 v.support.2 (v.range_mem z hz)

theorem centre : v.x ∈ Icc (0:ℝ) 1 := Icc_subset_Icc v.support.1 v.support.2 v.origin

theorem lower : (A-v.x)/v.h ≤ -256 := (div_le_iff₀ v.pos).mpr (by linarith [v.left])
theorem upper : 257 ≤ (B-v.x)/v.h := (le_div_iff₀ v.pos).mpr (by linarith [v.right])

theorem spike : SpikeGrid v.grid v.cuts v.size v.u :=
  sampleSites_spikeGrid v.a v.mesh v.fine v.lower v.upper

theorem finite : v.grid.Finite := sampleSites_finite v.a _ _ v.mesh

theorem anchors : GuardSites v.grid := sampleSites_guards v.a v.mesh v.fine v.lower v.upper

variable (f : ℝ → ℝ) [IsProbabilityMeasure (densLaw f)] (n : ℕ)

def height := √(1/((n:ℝ)*v.h*f v.x))
def jump := √(1/((n:ℝ)*v.h*v.u*f v.x))
def path := relativeCounts (densLaw f) n (v.height f n) v.loc
def walkSites (j : ℕ) := v.loc (v.cuts j)

def trial (κ R : ℝ) : Trial Batch where
  grid := v.grid
  window := Icc (-256-R) (257+R)
  sites := v.cuts
  N := v.size
  M := ⌊κ/v.u⌋₊
  u := v.u
  scale := √v.u
  path := v.path f n
  walk := empirical (densLaw f) n v.walkSites (v.jump f n)
  central := v.spike.empirical_central (sampleSites_cover v.a v.mesh) v.pos v.in_support

theorem inside (κ : ℝ) {R : ℝ} (hR : 0 ≤ R) : (v.trial f n κ R).Inside := by
  have h : Icc (-256:ℝ) 257 ⊆ Icc (-256-R) (257+R) :=
    Icc_subset_Icc (by linarith) (by linarith)
  exact ⟨h,v.spike.site_mem h⟩

/-- The whole guard grid can overlap. Only the physical regions of the
truncated trials enter the independence statement. -/
theorem independent {r : ℕ} (V : Fin r → SampleBlock A B) (κ : ℝ) {R : ℝ}
    (hR : 0 ≤ R) (hl : ∀ i, A ≤ (V i).loc (-256-R))
    (hd : Pairwise (fun i j => Disjoint ((V i).region R) ((V j).region R))) :
    iIndepSet (fun i => ((V i).trial f n κ R).localFail) (poissonSample (densLaw f) n) := by
  refine Trial.independent_counts (T := fun i => (V i).trial f n κ R)
    (x := fun i => (V i).loc) (c := fun i => (V i).height f n)
    (l := fun i => (V i).loc (-256-R)) (d := fun i => (V i).loc (257+R))
    (fun i => (V i).finite) (fun _ => rfl) (fun i => (V i).inside f n κ hR)
    hd (fun i => (V i).support.1.trans (hl i)) ?_ ?_
  · intro i
    exact ⟨(V i).mono (by linarith),(V i).mono (by linarith)⟩
  · exact fun i z hz => ⟨(V i).mono hz.2.1,(V i).mono hz.2.2⟩

end SampleBlock
end OracleCount.GridCone
