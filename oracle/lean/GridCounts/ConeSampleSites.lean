module
public import GridCounts.ConeLine
public import GridCounts.ConeDistantGuard
import Mathlib.Tactic

/-! # Observed lattice sites on the sample interval

For oracle/notes/ratio-one-general.md, §3, Lemma 1. Restrict the
translated lattice to the interval where the density is controlled.
One-sided rounding into the interval handles the two buffer endpoints
even when they are not grid sites.
-/

open Set
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {u A B : ℝ}

theorem mem_lattice_shift {a b z : ℝ} :
    z ∈ latticeSites (a-b) u ↔ b+z ∈ latticeSites a u := by
  constructor <;> rintro ⟨i,hi⟩ <;> exact ⟨i,by linarith⟩

theorem sampleSites_finite (a A B : ℝ) (hu : 0 < u) :
    (latticeSites a u ∩ Icc A B).Finite := by
  simpa using latticeSites_finite a A (B-A) hu

theorem latticeGrid_mono (a : ℝ) (hu : 0 < u) : Monotone (latticeGrid a u) := by
  intro i j hij
  unfold latticeGrid
  gcongr

theorem sampleSites_cover (a : ℝ) (hu : 0 < u) :
    ∀ z ∈ latticeSites a u ∩ Icc A B, |z-1/2| ≤ 1/10^11 →
      ∃ j ≤ latticeSize a u, latticeGrid a u j = z :=
  fun z hz => lattice_cover a hu z hz.1

theorem sampleSites_spikeGrid (a : ℝ) (hu : 0 < u) (hf : u ≤ 1/10^11)
    (hA : A ≤ -256) (hB : 257 ≤ B) :
    SpikeGrid (latticeSites a u ∩ Icc A B) (latticeGrid a u) (latticeSize a u) u := by
  have h := lattice_spikeGrid a hu hf
  exact ⟨hu,h.site_mem (Icc_subset_Icc hA hB),h.regular,h.left,h.right⟩

theorem sampleSites_guards (a : ℝ) (hu : 0 < u) (hf : u ≤ 1/10^11)
    (hA : A ≤ -256) (hB : 257 ≤ B) :
    GuardSites (latticeSites a u ∩ Icc A B) := by
  obtain ⟨l,hl,hl'⟩ := lattice_dense a hu hf (-200)
  obtain ⟨r,hr,hr'⟩ := lattice_dense a hu hf 200
  refine ⟨⟨l,⟨hl,?_⟩,?_⟩,⟨r,⟨hr,?_⟩,?_⟩⟩ <;>
    constructor <;> linarith [abs_le.mp hl',abs_le.mp hr']

/-- Round right on the left buffer, left on the right buffer. The
rounded site need only belong to the sample interval. -/
theorem sampleSites_dense (a : ℝ) (hu : 0 < u) (hf : u ≤ 1/10^11)
    (hA : A ≤ -256) (hB : 257 ≤ B) :
    ∀ z ∈ buffers, ∃ r ∈ latticeSites a u ∩ Icc A B, |r-z| ≤ 1/10^11 := by
  rintro z (⟨hl,hr⟩ | ⟨hl,hr⟩)
  · let i := ⌈(z-a)/u⌉
    have hlo := (div_le_iff₀ hu).mp (Int.le_ceil ((z-a)/u))
    have hhi := (lt_div_iff₀ hu).mp (show (i:ℝ)-1 < (z-a)/u by
      unfold i; linarith [Int.ceil_lt_add_one ((z-a)/u)])
    refine ⟨a+u*i,⟨⟨i,rfl⟩,?_⟩,abs_le.mpr ?_⟩ <;> unfold i at * <;> constructor <;> linarith
  · let i := ⌊(z-a)/u⌋
    have hlo := (div_lt_iff₀ hu).mp (Int.lt_floor_add_one ((z-a)/u))
    have hhi := (le_div_iff₀ hu).mp (Int.floor_le ((z-a)/u))
    refine ⟨a+u*i,⟨⟨i,rfl⟩,?_⟩,abs_le.mpr ?_⟩ <;> unfold i at * <;> constructor <;> linarith

end OracleCount.GridCone
