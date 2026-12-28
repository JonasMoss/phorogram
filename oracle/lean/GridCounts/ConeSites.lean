module
public import GridCounts.ConeLattice

/-! The sites of a local test for oracle/notes/ratio-one-general.md, §3,
Lemma 1. Include the two outer buffer endpoints so that increments to
more distant sites can be measured from them. They are test sites only.
-/

open Set
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

def localSites (a u b R : ℝ) : Set ℝ :=
  (latticeSites (a-b) u ∪ {(-256:ℝ),257}) ∩ Icc (-256-R) (257+R)

def shiftedPath (Y : ℝ → ℝ) (b z : ℝ) : ℝ := Y (b+z) - Y b

theorem localSites_countable (a u b R : ℝ) : (localSites a u b R).Countable :=
  ((countable_range _).union ((countable_singleton _).insert _)).mono inter_subset_left

variable {u R : ℝ}

theorem local_spikeGrid (a b : ℝ) (hR : 0 < R) (hu : 0 < u) (hf : u ≤ 1/10^11) :
    SpikeGrid (localSites a u b R) (latticeGrid (a-b) u) (latticeSize (a-b) u) u := by
  have h := lattice_spikeGrid (a-b) hu hf
  refine ⟨hu, ?_, h.regular, h.left, h.right⟩
  intro i hi
  refine ⟨Or.inl (h.mem i hi), ?_, ?_⟩
  · linarith only [hR,h.regular i hi,h.left.1,mul_nonneg hu.le (Nat.cast_nonneg (α := ℝ) i)]
  · have hle := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr hi) hu.le
    linarith only [hR,h.regular i hi,h.regular _ le_rfl,h.right.2,hle]

theorem local_cover (a b : ℝ) (hu : 0 < u) :
    ∀ z ∈ localSites a u b R, |z-1/2| ≤ 1/10^11 →
      ∃ j ≤ latticeSize (a-b) u, latticeGrid (a-b) u j = z := by
  intro z hz hh
  apply lattice_cover _ hu z _ hh
  exact hz.1.resolve_right (by
    simp only [mem_insert_iff,mem_singleton_iff]
    rintro (rfl|rfl) <;> norm_num at hh)

end OracleCount.GridCone
