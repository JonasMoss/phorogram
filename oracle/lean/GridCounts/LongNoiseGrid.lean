module
public import GridCounts.ConeLattice
import Mathlib.Tactic

/-! # A finite list of candidate subintervals

For oracle/notes/ratio-one-general.md, §2, Long bins.
When G ≤ n the translated grid has at most n+1 sites in [0,1].
Their indices can be recovered from the integer parts of G*x.
-/

open MeasureTheory Set Real Filter
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

theorem long_noise_grid {n : ℕ} {G : ℝ} (hg : 0 < G) (hn : G ≤ n) (a : ℝ) :
    ∃ y : Fin (n+1) → ℝ, ∀ x ∈ latticeSites a (1/G), x ∈ Icc (0:ℝ) 1 → ∃ i, y i = x := by
  refine ⟨fun i => a+1/G*((i.val:ℝ)-(⌊G*a⌋:ℤ)),?_⟩
  rintro _ ⟨k,rfl⟩ hx
  let x := a+1/G*k
  have he : G*x = G*a+k := by unfold x; field_simp
  have h0 : 0 ≤ G*x := mul_nonneg hg.le hx.1
  have h1 : G*x ≤ n := (mul_le_of_le_one_right hg.le hx.2).trans hn
  have hle : ⌊G*x⌋₊ ≤ n := by exact_mod_cast (Nat.floor_le h0).trans h1
  refine ⟨⟨⌊G*x⌋₊,Nat.lt_succ_of_le hle⟩,?_⟩
  have hcast : (⌊G*x⌋₊:ℝ) = (⌊G*a⌋:ℤ)+ (k:ℝ) := by
    rw [← Int.cast_natCast,Int.natCast_floor_eq_floor h0,he,Int.floor_add_intCast,Int.cast_add]
  dsimp only
  rw [hcast,add_sub_cancel_left]

end OracleCount.GridCone
