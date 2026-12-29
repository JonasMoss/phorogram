module
public import GridCounts.StableSlideAlone
import Mathlib.Tactic

/-! # Rounding and bounding possible slope predictions

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
A difference of O(D) between the two slopes costs a bounded number of test directions. The common upper bound on the absolute slope controls the drift on all sufficiently fine meshes.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


def slideLabels (C : ℝ) := Finset.Icc (-⌈32*C+34⌉) ⌈32*C+34⌉

theorem mem_slideLabels {s t D C : ℝ} (hD : 0 < D)
    (he : |s-t| ≤ (4*C+4)*D) :
    ⌊8*s/D⌋ - ⌊8*t/D⌋ ∈ slideLabels C := by
  have hh : |8*s/D-8*t/D| ≤ 32*C+32 := by
    rw [← sub_div,← mul_sub,abs_div,abs_of_pos hD,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 8)]
    apply (div_le_iff₀ hD).mpr
    linarith only [he]
  rw [slideLabels,Finset.mem_Icc]
  have hceil := Int.le_ceil (32*C+34)
  constructor <;> apply (Int.cast_le (R:=ℝ)).mp <;> push_cast <;>
    linarith only [abs_le.mp hh,hceil,Int.floor_le (8*s/D),Int.floor_le (8*t/D),
      Int.lt_floor_add_one (8*s/D),Int.lt_floor_add_one (8*t/D)]

theorem slideDir_small {s D L P : ℝ} (hD : 0 < D) (hL : L ≤ D)
    (hp : 0 < P) (hs : |s| ≤ P) (hd : D ≤ 1) (hd' : D ≤ (1/(P+1))^2) :
    |slideDir D ⌊8*s/D⌋| * √L ≤ 1 := by
  have hm : |slideDir D ⌊8*s/D⌋-s| ≤ D/8 := slideBand_cover hD s
  have h₁ : |slideDir D ⌊8*s/D⌋| ≤ P+1 := by
    apply abs_le.mpr
    constructor <;> linarith only [abs_le.mp hm,hd,abs_le.mp hs]
  have h₂ : √L ≤ 1/(P+1) := (Real.sqrt_le_sqrt (hL.trans hd')).trans_eq
    (Real.sqrt_sq (by positivity))
  exact (mul_le_mul h₁ h₂ (by positivity) (by positivity)).trans_eq (by field_simp)

theorem slideIndex_interval {p h b : ℝ} (hh : 0 < h) (hp : 3*h ≤ p) (hb : 3*h ≤ b) :
    p-b ≤ slideIndex h p*h ∧ slideIndex h p*h ≤ p := by
  have he : slideIndex h p+2 = ⌊p/h⌋₊ := by
    refine Nat.sub_add_cancel (Nat.le_floor ((le_div_iff₀ hh).mpr ?_))
    push_cast
    linarith only [hh,hp]
  have hl := (le_div_iff₀ hh).mp (Nat.floor_le (div_nonneg (by linarith only [hh,hp]) hh.le :
    0 ≤ p/h))
  have hu := (div_lt_iff₀ hh).mp (Nat.lt_floor_add_one (p/h))
  rw [← he] at hl hu
  push_cast at hl hu
  constructor <;> linarith only [hl,hu,hh,hb]

end OracleCount.GridCone
