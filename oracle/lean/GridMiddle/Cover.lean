module

public import GridFine.BadCells
public import Mathlib.NumberTheory.Harmonic.Bounds

open Real
noncomputable section
@[expose] public section
namespace OracleCount.GridMiddle
open GridFine

/-- Retain the 1/r saving from the cover of the r-th denominator.
Replacing it by 1 loses a polynomial factor on sparse grids. -/
theorem harmonic_cover {n G W : ℕ} {β M T : ℝ} (hn : 0 < n) (hg : 0 < G)
    (hβ : 0 < β) (hw : 64 ≤ β*W) (hm : 0 ≤ M) (ht : 0 < T) (hmt : M/T ≤ 1/2) :
    ((badCells n G W β M T).card:ℝ) ≤
      256*G/(β*W)*(1+log (⌊4/β⌋₊:ℝ)) +
        128*((n:ℝ)/G)*(M/T)*G/β^2 + 128*((n:ℝ)/G)/β^2 := by
  let R := ⌊4/β⌋₊
  let ν := (n:ℝ)/G
  have hv : 0 < ν := by unfold ν; positivity
  have hR : (R:ℝ) ≤ 4/β := Nat.floor_le (by positivity)
  have hW : (0:ℝ) < W := by by_contra! h; nlinarith
  have hh : ∑ r ∈ Finset.Icc 1 R, (1:ℝ)/r ≤ 1+log R := by
    have h := harmonic_le_one_add_log R
    rw [harmonic_eq_sum_Icc] at h
    push_cast at h
    simpa using h
  refine (badCells_sum hn hg hβ hw hm ht hmt).trans ?_
  calc _ ≤ ∑ r ∈ Finset.Icc 1 R,
            (256*G/(β*W)*(1/(r:ℝ)) + 4/β*(8*ν*(M/T)*G+8*ν)) := by
          refine Finset.sum_le_sum fun r hr => ?_
          have hr' : (r:ℝ) ≤ 4/β := (Nat.cast_le.mpr (Finset.mem_Icc.mp hr).2).trans hR
          refine add_le_add (le_of_eq ?_) (mul_le_mul_of_nonneg_right hr' (by positivity))
          ring
       _ ≤ 256*G/(β*W)*(1+log R) + 4/β*(4/β*(8*ν*(M/T)*G+8*ν)) := by
          rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Nat.card_Icc,
            Nat.add_sub_cancel,nsmul_eq_mul]
          gcongr
       _ = _ := by unfold ν R; ring

end OracleCount.GridMiddle
