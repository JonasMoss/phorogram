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

/-- Exact cubic cost of approximating a linear target of unit slope. -/
theorem targetBias_id {a b : ℝ} (h : a < b) :
    targetBias id a b = (b-a)^3 / 12 := by
  have he := edge_cell (Y := fun _ => 0) (D := fun _ => 0)
    (q := fun x => a+x) (continuous_const.add continuous_id) h.ne' 0
  rw [edge, abs_of_pos (sub_pos.mpr h),
    intervalIntegral.integral_comp_add_left (fun x : ℝ => x) a,
    intervalIntegral.integral_comp_add_left (fun x : ℝ => x^2) a,
    add_zero, add_sub_cancel, integral_id, integral_pow] at he
  norm_num [cell] at he
  change bias (fun x => a+x) (b-a) = _
  rw [he]
  have hb : 0 < b-a := sub_pos.mpr h
  field_simp
  ring

variable {a price t : ℝ} {Y : ℝ → ℝ} {x : ℕ → ℝ} {n : ℕ}

/-- The normalized fee at translated sites equals the integer lattice
cost. An arbitrary common additive constant in the heights cancels. -/
theorem fee_lattice {X : ℤ → ℝ} {v θ : ℝ} (hu : 0 < u) (hθ : θ = u^3)
    (hY : ∀ i : ℤ, Y (a+u*i) = √u * X i + v) {i j : ℤ} (hij : i < j) :
    fee Y id price (a + u*i) (a + u*j) =
      θ*((j:ℝ)-i)^3/12 + (X j - X i)^2/((j:ℝ)-i) + price := by
  have hij' : (i:ℝ) < j := by exact_mod_cast hij
  have h : a + u*i < a + u*j :=
    add_lt_add_right (mul_lt_mul_of_pos_left hij' hu) a
  rw [fee, energy, targetBias_id h, hY, hY, add_sub_add_right_eq_sub, ← mul_sub,
    mul_pow, Real.sq_sqrt hu.le, add_sub_add_left_eq_sub, ← mul_sub, mul_pow, hθ,
    mul_div_mul_left _ _ hu.ne', add_comm ((X j-X i)^2/_)]

/-- A single reference spike forces the same interior site for all
admissible prices and every best path crossing the two buffers. -/
theorem ReferenceSpike.lattice_knot (e : ReferenceSpike (latticeSites a u) Y t)
    (hu : 0 < u) (hf : u ≤ 1/10^11) (hl : -(u/10^13) ≤ price) (hp : price ≤ 1/10^26)
    (hx : BestPath (latticeSites a u) (fee Y id price) x n)
    (ha : x 0 ≤ -256) (hb : 257 ≤ x n) :
    ∃ k, 0 < k ∧ k < n ∧ x k = t := by
  have hd : SmallDrift 0 := by
    refine ⟨rfl, fun z w => ?_⟩
    simp only [Pi.zero_apply, sub_zero, abs_zero]
    positivity
  have hs := e.stable hd
  rw [sub_zero] at hs
  have hq : NearLine id := by
    refine ⟨continuous_id, 1, abs_one, fun z w => ?_⟩
    simp only [id_eq, one_mul, sub_self, abs_zero]
    positivity
  exact hx.spike hs.1 hs.2 hq (fun z _ => lattice_dense a hu hf z)
    hu (lattice_sep a hu) hl hp ha hb

end OracleCount.GridCone
