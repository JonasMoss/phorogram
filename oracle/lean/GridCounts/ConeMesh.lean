module
public import GridCounts.ConeTube

/-! # Rounding the short central interval

Lemma 1 of oracle/notes/ratio-one-general.md, step 1. The first and last
grid points may each be one mesh away from the respective endpoints.
-/

open Set Filter MeasureTheory
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

structure SpikeGrid (S : Set ℝ) (g : ℕ → ℝ) (N : ℕ) (u : ℝ) : Prop where
  mesh : 0 < u
  mem : ∀ i ≤ N, g i ∈ S
  regular : ∀ i ≤ N, g i = g 0 + u * i
  left : g 0 ∈ Icc (1/2-1/10^11) (1/2-1/10^11+u)
  right : g N ∈ Icc (1/2+1/10^11-u) (1/2+1/10^11)

namespace SpikeGrid
variable {S U : Set ℝ} {g : ℕ → ℝ} {N : ℕ} {u κ : ℝ} (d : SpikeGrid S g N u)
include d

theorem width (i : ℕ) (hi : i ≤ N) (j : ℕ) (hj : j ≤ N) :
    |g j-g i| = u * (Nat.dist i j : ℝ) := by
  rw [d.regular j hj, d.regular i hi, add_sub_add_left_eq_sub, ← mul_sub,
    abs_mul, abs_of_pos d.mesh]
  rcases le_total i j with h|h
  · rw [show Nat.dist i j = j-i by unfold Nat.dist; omega, Nat.cast_sub h,
      abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h))]
  · rw [show Nat.dist i j = i-j by unfold Nat.dist; omega, Nat.cast_sub h,
      abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h))]

theorem near (hu : u ≤ 1/10^12) (t : ℝ) (ht : |t-1/2| ≤ 1/10^12) :
    ∃ j ≤ N, |g j-t| ≤ u := by
  obtain ⟨j,_,hj,hl,hr⟩ := first_change (P := fun k => t ≤ g k)
    (Nat.zero_le N) (by linarith [abs_le.mp ht,d.left.2])
    (by linarith [abs_le.mp ht,d.right.1])
  have he : g (j+1) = g j + u := by
    rw [d.regular _ hj, d.regular j hj.le, Nat.cast_succ]
    ring
  exact ⟨j+1,hj,by rw [abs_of_nonneg (sub_nonneg.mpr hr)]; linarith⟩

theorem trial (hu : u ≤ 1/10^12) (hU : Icc (-256) 257 ⊆ U) (κ : ℝ) :
    TrialGrid S U g N ⌊κ/u⌋₊ κ := by
  have hp := d.mesh
  refine ⟨hU,?_,?_,?_⟩
  · intro i hi
    refine ⟨d.mem i hi,abs_le.mpr ?_⟩
    have hm := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr hi) hp.le
    have h0 := mul_nonneg hp.le (Nat.cast_nonneg (α := ℝ) i)
    constructor <;> linarith [d.regular i hi,d.regular N le_rfl,d.left.1,d.right.2]
  · intro i hi ht
    have h₁ : (N:ℝ)*u ≤ (4*i:ℕ)*u := by
      push_cast
      linarith [d.regular i hi,d.regular N le_rfl,d.left.2,d.right.2,abs_le.mp ht]
    have h₂ : ((4*i:ℕ):ℝ)*u ≤ ((3*N:ℕ):ℝ)*u := by
      push_cast
      linarith [d.regular i hi,d.regular N le_rfl,d.left.1,d.right.1,abs_le.mp ht]
    exact ⟨Nat.cast_le.mp (le_of_mul_le_mul_right h₁ hp),
      Nat.cast_le.mp (le_of_mul_le_mul_right h₂ hp)⟩
  · intro i hi j hj hd
    rw [d.width i hi j hj, mul_comm]
    exact ((div_lt_iff₀ hp).mp (Nat.lt_of_floor_lt hd)).le

theorem radius (hu : u ≤ κ) (hk : κ ≤ 1/10^13) :
    0 < ⌊κ/u⌋₊ ∧ 128*⌊κ/u⌋₊ ≤ N := by
  have hp := d.mesh
  have hf := (le_div_iff₀ hp).mp (Nat.floor_le (div_nonneg (hp.le.trans hu) hp.le))
  refine ⟨Nat.floor_pos.mpr ((le_div_iff₀ hp).mpr (by simpa)), ?_⟩
  apply Nat.cast_le (α := ℝ) |>.mp
  apply le_of_mul_le_mul_right _ hp
  push_cast
  linarith [d.regular N le_rfl,d.left.2,d.right.1]

end SpikeGrid
end OracleCount.GridCone
