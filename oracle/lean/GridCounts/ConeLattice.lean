module

public import GridCounts.ConeLocal
public import GridCounts.ConeBrownian
public import GridCounts.ConeMesh
import Mathlib.Tactic

/-!
# The common knot on a translated lattice

For the Gaussian lattice of oracle/notes/ratio-one-general.md, §3,
Lemma 1. In natural coordinates the lattice spacing is u, the path
is multiplied by √u, and the slope of the target is one. Returning
to integer sites gives cubic coefficient θ = u³.
-/

open Set Real
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

/-- The lattice with arbitrary origin a and spacing u. -/
def latticeSites (a u : ℝ) : Set ℝ := range (fun i : ℤ => a + u*i)

/-- Start at the first site weakly to the right of the left spike boundary. -/
def latticeGrid (a u : ℝ) (j : ℕ) : ℝ :=
  a + u*(⌈(1/2-1/10^11-a)/u⌉ : ℤ) + u*j

/-- Last index in the spike, numbering from zero. -/
def latticeSize (a u : ℝ) : ℕ := ⌊(1/2+1/10^11-latticeGrid a u 0)/u⌋₊

variable {u : ℝ}

theorem lattice_spikeGrid (a : ℝ) (hu : 0 < u) (hf : u ≤ 1/10^11) :
    SpikeGrid (latticeSites a u) (latticeGrid a u) (latticeSize a u) u := by
  have left : latticeGrid a u 0 ∈ Icc (1/2-1/10^11) (1/2-1/10^11+u) := by
    let z := 1/2-1/10^11-a
    have lo := (div_le_iff₀ hu).mp (Int.le_ceil (z/u))
    have hi := (lt_div_iff₀ hu).mp (show (⌈z/u⌉:ℝ) - 1 < z/u by
      linarith [Int.ceil_lt_add_one (z/u)])
    unfold z at *
    simp only [latticeGrid, Nat.cast_zero, mul_zero, add_zero]
    constructor <;> linarith
  have reg (j : ℕ) : latticeGrid a u j = latticeGrid a u 0 + u*j := by simp [latticeGrid]
  refine ⟨hu, ?_, fun j _ => reg j, left, ?_⟩
  · intro j _
    refine ⟨⌈(1/2-1/10^11-a)/u⌉ + j, ?_⟩
    simp [latticeGrid, mul_add, add_assoc]
  · let z := 1/2+1/10^11-latticeGrid a u 0
    have hz : 0 ≤ z := by unfold z; linarith [left.2]
    have h₁ := (le_div_iff₀ hu).mp (Nat.floor_le (div_nonneg hz hu.le))
    have h₂ := (div_lt_iff₀ hu).mp (Nat.lt_floor_add_one (z/u))
    rw [reg]
    unfold latticeSize
    unfold z at *
    constructor <;> linarith

theorem lattice_cover (a : ℝ) (hu : 0 < u) :
    ∀ z ∈ latticeSites a u, |z-1/2| ≤ 1/10^11 →
      ∃ j ≤ latticeSize a u, latticeGrid a u j = z := by
  rintro _ ⟨i,rfl⟩ hz
  obtain ⟨hl,hr⟩ := abs_le.mp hz
  let k := ⌈(1/2-1/10^11-a)/u⌉
  have hk : k ≤ i := Int.ceil_le.mpr ((div_le_iff₀ hu).mpr (by linarith))
  let j := (i-k).toNat
  have he : (j:ℝ) = (i:ℝ) - k := by
    rw [← Int.cast_sub]
    exact_mod_cast Int.toNat_of_nonneg (sub_nonneg.mpr hk)
  have eq : latticeGrid a u j = a + u*i := by
    change a + u*k + u*(j:ℝ) = _
    rw [he]
    ring
  refine ⟨j, Nat.le_floor ((le_div_iff₀ hu).mpr ?_), eq⟩
  change (j:ℝ)*u ≤ 1/2+1/10^11 - (a + u*k + u*(0:ℕ))
  push_cast
  linarith [show a + u*k + u*(j:ℝ) = a + u*i from eq]

theorem lattice_sep (a : ℝ) (hu : 0 < u) :
    ∀ y ∈ latticeSites a u, ∀ z ∈ latticeSites a u, y < z → u ≤ z-y := by
  rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ h
  have h₁ : (i:ℝ) < j := lt_of_mul_lt_mul_left (lt_of_add_lt_add_left h) hu.le
  have h₂ : i+1 ≤ j := by exact Int.add_one_le_of_lt (by exact_mod_cast h₁)
  have h₃ : (i:ℝ)+1 ≤ j := by exact_mod_cast h₂
  linarith [mul_le_mul_of_nonneg_left h₃ hu.le]

theorem lattice_dense (a : ℝ) (hu : 0 < u) (hf : u ≤ 1/10^11) :
    ∀ z : ℝ, ∃ r ∈ latticeSites a u, |r-z| ≤ 1/10^11 := by
  intro z
  let i := ⌈(z-a)/u⌉
  have lo := (div_le_iff₀ hu).mp (Int.le_ceil ((z-a)/u))
  have hi := (lt_div_iff₀ hu).mp (show (i:ℝ) - 1 < (z-a)/u by
    unfold i; linarith [Int.ceil_lt_add_one ((z-a)/u)])
  refine ⟨a+u*i,⟨i,rfl⟩, abs_le.mpr ?_⟩
  unfold i at *
  constructor <;> linarith

end OracleCount.GridCone
