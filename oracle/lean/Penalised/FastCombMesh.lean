module
public import Penalised.FastCombTent
import Mathlib.Tactic

/-! Linear interpolation on whole groups of mesh increments. At a common endpoint either neighboring formula gives the same value. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.CombMesh
open Real Set CombTent
open scoped Classical

variable {q : ℕ} {d x y w b : ℝ}

def base (q : ℕ) (d : ℝ) (i : ℕ) := (↑(i/q*q):ℝ)*d
def step (q : ℕ) (d : ℝ) := q*d

def interpolate (F : ℝ → ℝ) (a h u : ℝ) :=
  ((a+h-u)*F a + (u-a)*F (a+h))/h

def node (F : ℝ → ℝ) (q : ℕ) (d : ℝ) (i : ℕ) :=
  interpolate F (base q d i) (step q d) (i*d)

theorem pos (hq : 0 < q) (hd : 0 < d) : 0 < step q d := mul_pos (Nat.cast_pos.mpr hq) hd

theorem cover (hq : 0 < q) (hd : 0 < d) (i : ℕ) :
    base q d i ≤ i*d ∧ (i:ℝ)*d+d ≤ base q d i + step q d := by
  have he : i+1 ≤ i/q*q+q := by
    simpa [Nat.mul_add,Nat.mul_comm] using Nat.succ_le_of_lt (Nat.lt_mul_div_succ i hq)
  exact ⟨mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.div_mul_le_self i q)) hd.le,by
    unfold base step
    simpa [add_mul] using mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr he) hd.le⟩

theorem at_left (F : ℝ → ℝ) (a : ℝ) {h : ℝ} (hh : 0 < h) :
    interpolate F a h a = F a := by
  unfold interpolate
  field_simp
  ring

theorem at_right (F : ℝ → ℝ) (a : ℝ) {h : ℝ} (hh : 0 < h) :
    interpolate F a h (a+h) = F (a+h) := by
  unfold interpolate
  field_simp
  ring

theorem zero (F : ℝ → ℝ) (hq : 0 < q) (hd : 0 < d) : node F q d 0 = F 0 := by
  simpa [node,base] using at_left F 0 (pos hq hd)

theorem next_node (F : ℝ → ℝ) (hq : 0 < q) (hd : 0 < d) (i : ℕ) :
    node F q d (i+1) = interpolate F (base q d i) (step q d) (i*d+d) := by
  unfold node
  rw [Nat.cast_add_one,add_mul,one_mul]
  rcases (Nat.div_le_div_right (Nat.le_succ i) (c := q)).eq_or_lt with he|he
  · rw [base,base,he]
  have h₁ := Nat.div_mul_le_self (i+1) q
  have h₂ : i/q*q+q ≤ (i+1)/q*q := by simpa [Nat.add_mul] using Nat.mul_le_mul_right q he
  have h₃ : i+1 ≤ i/q*q+q := by
    simpa [Nat.mul_add,Nat.mul_comm] using Nat.succ_le_of_lt (Nat.lt_mul_div_succ i hq)
  have ha : base q d (i+1) = (i:ℝ)*d+d := by
    unfold base
    rw [show (i+1)/q*q = i+1 by omega,Nat.cast_add_one,add_mul,one_mul]
  have hb : base q d i + step q d = (i:ℝ)*d+d := by
    unfold base step
    rw [← add_mul,← Nat.cast_add,show i/q*q+q = i+1 by omega,Nat.cast_add_one,add_mul,one_mul]
  rw [ha,at_left _ _ (pos hq hd),← hb,at_right _ _ (pos hq hd)]

def slope (F : ℝ → ℝ) (q : ℕ) (d : ℝ) (i : ℕ) :=
  (F (base q d i + step q d)-F (base q d i))/step q d

theorem increment (F : ℝ → ℝ) (hq : 0 < q) (hd : 0 < d) (i : ℕ) :
    node F q d (i+1) - node F q d i = d * slope F q d i := by
  rw [next_node F hq hd]
  unfold node interpolate slope
  ring

theorem constant (F : ℝ → ℝ) {i j : ℕ} (he : i/q = j/q) :
    slope F q d i = slope F q d j := by simp [slope,base,he]

theorem capped (hq : 0 < q) (hd : 0 < d) (i : ℕ) :
    |slope (tent x y b w) q d i| ≤ 1 := by
  rw [slope,abs_div,abs_of_pos (pos hq hd),div_le_iff₀ (pos hq hd),one_mul]
  exact (lip ..).trans_eq (by rw [add_sub_cancel_left,abs_of_pos (pos hq hd)])

end OracleCount.Penalised.Extreme.Fast.CombMesh
