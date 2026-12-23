module

public import PhiFinite.WindowDefs
public import PhiFinite.KinkDefs
public import SharpCount.Pins
public import SharpCount.ShiftCost

/-! # Chains as partitions: definitions

Section 8 of `oracle/notes/phi-law-finite.md`. `SharpCount.Mesh` has a path W = `path δ g`,
partitions π, the cost `tot (cst δ W) π p q`, the least cost `best (cst δ W) p q` and the slope
`Slp δ W π x` at a cell x. This is `slope g i j / √δ`, so the units are those of `kinkSum`.

The chains of the two meshes δ = pd and δ' = p'd are partitions of the common mesh d, by k ↦ pk.
Their paths are `groupSum p g` and `groupSum p' g` for one path g on the mesh d. -/

@[expose] public section
noncomputable section
namespace OracleCount.PhiFinite
open SharpRisk MeshExcess
open SharpCount.Mesh (path cst tot best lo hi wid Slp cellSlope second Flat FlatAt)

/-- The chain P of the mesh pd as a partition of the mesh d. -/
def spread (p : ℕ) (P : Finset ℕ) : Finset ℕ := P.image (p * ·)

/-- A partition of the cells 0, …, m-1. -/
def Part (π : Finset ℕ) (m : ℕ) : Prop := 0 ∈ π ∧ m ∈ π ∧ ∀ k ∈ π, k ≤ m

/-- T(π): the variation of the mean slopes on the J intervals of H cells. -/
def cellVar (δ : ℝ) (W : ℕ → ℝ) (π : Finset ℕ) (H J : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (J-1),
    |cellSlope δ W π ((k+1)*H) H - cellSlope δ W π (k*H) H| / (H * δ)

/-- The sum over J intervals of the differences of the mean slopes of two partitions. -/
def cellDiff (δ : ℝ) (W : ℕ → ℝ) (π π' : Finset ℕ) (H J : ℕ) : ℝ :=
  ∑ k ∈ Finset.range J, |cellSlope δ W π (k*H) H - cellSlope δ W π' (k*H) H| / (H * δ)

/-- The points in C can be used as pins for π: they are even, the path is flat around them up to the
distance Λ, the bins of π near them are not long, and their neighbourhoods are disjoint. G is the
guard, Gδ ≤ γ. -/
def Pinned (δ γ : ℝ) (G Λ : ℕ) (W : ℕ → ℝ) (π : Finset ℕ) (m : ℕ) (C : Finset ℕ) : Prop :=
  ∀ c ∈ C, Even c ∧ Λ ≤ c ∧ c + Λ ≤ m ∧ (∀ x, c ≤ x + Λ → x ≤ c + Λ → Flat δ W γ c x) ∧
    c ≤ lo π (c-G) + Λ ∧ hi π (c+G-1) ≤ c + Λ ∧ ∀ c' ∈ C, c < c' → c + 2*Λ ≤ c'

end OracleCount.PhiFinite
