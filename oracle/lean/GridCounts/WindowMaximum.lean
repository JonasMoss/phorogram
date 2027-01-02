module
public import GridCounts.WindowSample
import Mathlib.Tactic

/-! # A measurable maximum over all window fits

For oracle/notes/ratio-one-general.md, §3, Corollary 3. Count the most
knots any eligible fit can have in each unit cell. Zero is included
for empty families. The grid gives finite moments for each sample size.
A uniform estimate of the right order still requires Lemma 2.
-/

open Set MeasureTheory Real Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {n r : ℕ} {T G β₀ a A B L U σ : ℝ}

def cellCounts (T G β₀ a A B L U σ : ℝ) (i : Fin r) (z : Fin n → ℝ) : Set ℕ :=
  insert 0 {k | ∃ q β x j, WindowFit z T G β₀ a A B L U σ q β x j ∧
    (x '' Iic j ∩ windowCell T L U i).ncard = k}

def cellMax (T G β₀ a A B L U σ : ℝ) (i : Fin r) (z : Fin n → ℝ) : ℝ :=
  ↑(sSup (cellCounts T G β₀ a A B L U σ i z))

theorem cellMax_nonneg (i : Fin r) (z : Fin n → ℝ) :
    0 ≤ cellMax T G β₀ a A B L U σ i z := Nat.cast_nonneg _

private theorem cellCounts_bound (hg : 0 < G) (i : Fin r) (z : Fin n → ℝ) :
    (latticeSites a (1/G) ∩ windowCell T L U i).ncard ∈
      upperBounds (cellCounts T G β₀ a A B L U σ i z) := by
  rintro k (rfl|⟨q,β,x,j,h,rfl⟩)
  · exact Nat.zero_le _
  · refine ncard_le_ncard (inter_subset_inter ?_ Subset.rfl)
      (sampleSites_finite a _ _ (by positivity))
    rintro _ ⟨l,hl,rfl⟩
    exact h.best.mem _ hl

theorem cellMax_envelope (hg : 0 < G) :
    WindowEnvelope T G β₀ a A B L U σ (cellMax (r := r) (n := n) T G β₀ a A B L U σ) := by
  intro z q β x j h i
  exact Nat.cast_le.mpr (le_csSup ⟨_,cellCounts_bound hg i z⟩
    (Or.inr ⟨q,β,x,j,h,rfl⟩))

private theorem cellCounts_subset {z v : Fin n → ℝ} (i : Fin r)
    (he : EqOn (observedMass n (draw n z)) (observedMass n (draw n v))
      (latticeSites a (1/G))) :
    cellCounts T G β₀ a A B L U σ i z ⊆ cellCounts T G β₀ a A B L U σ i v := by
  rintro k (h|⟨q,β,x,j,h,rfl⟩)
  · exact Or.inl h
  refine Or.inr ⟨q,β,x,j,⟨h.slope,h.price,h.best.recost ?_,h.left,h.right,h.region⟩,rfl⟩
  intro l hl u hu _
  rw [windowFee,windowFee,histogramFee,histogramFee,he hu,he hl]

theorem cellMax_meas (hg : 0 < G) (i : Fin r) :
    Measurable (cellMax (n := n) T G β₀ a A B L U σ i) := by
  intro E _
  apply measurable_grid_event (a := a) hg
  intro z v he hz
  change cellMax T G β₀ a A B L U σ i v ∈ E
  unfold cellMax
  rw [Subset.antisymm (cellCounts_subset i he.symm) (cellCounts_subset i he)]
  exact hz

theorem cellMax_memLp {μ : Measure (Fin n → ℝ)} [IsFiniteMeasure μ]
    (hg : 0 < G) (i : Fin r) :
    MemLp (cellMax T G β₀ a A B L U σ i) 2 μ := by
  refine (memLp_const (p := 2) (μ := μ)
    ((latticeSites a (1/G) ∩ windowCell T L U i).ncard : ℝ)).mono'
    (cellMax_meas hg i).aestronglyMeasurable (.of_forall fun z => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (cellMax_nonneg i z)]
  exact Nat.cast_le.mpr (csSup_le ⟨0,Or.inl rfl⟩ (cellCounts_bound hg i z))

end OracleCount.GridCone
