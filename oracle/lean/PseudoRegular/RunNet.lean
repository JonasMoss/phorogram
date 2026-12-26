module

public import PseudoRegular.SamplingTails
import Mathlib.Tactic

/-! A net for the sampling test. Only round the ends of each nonempty prefix.
A code consists of a pair of grid indices and an integer count. -/
open Set
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

structure Code where
  l : ℕ
  r : ℕ
  m : ℕ
  deriving DecidableEq

def encode (D : ℕ) (x d : ℝ) (m : ℕ) : Code :=
  ⟨⌊x*D⌋₊,⌊(x+m*d)*D⌋₊,m⟩

def Code.step (c : Code) (D : ℕ) := ((c.r:ℝ)/D - (c.l:ℝ)/D)/c.m
def Code.knot (c : Code) (D i : ℕ) := (c.l:ℝ)/D + i * c.step D

variable {D m i : ℕ} {x y d : ℝ}

theorem floor_window (hd : 0 < D) (hx : 0 ≤ x) :
    x - (⌊x*D⌋₊:ℝ)/D ∈ Ico (0:ℝ) (1/D) := by
  have hp : (0:ℝ) < D := by exact_mod_cast hd
  refine ⟨sub_nonneg.mpr (GridApprox.left_le hd hx),?_⟩
  rw [sub_div' hp.ne',div_lt_div_iff_of_pos_right hp]
  linarith [Nat.lt_floor_add_one (x*D)]

theorem encode_length (hd : 0 < D) (hx : 0 ≤ x) (hw : 1/(D:ℝ) ≤ d) :
    (encode D x d m).l + m ≤ (encode D x d m).r := by
  have hp : (0:ℝ) < D := by exact_mod_cast hd
  simp only [encode]
  apply Nat.le_floor
  push_cast
  have hh := mul_le_mul_of_nonneg_left ((div_le_iff₀ hp).mp hw) (Nat.cast_nonneg m)
  linarith [Nat.floor_le (mul_nonneg hx hp.le)]

theorem encode_step (hd : 0 < D) (hx : 0 ≤ x) (hw : 1/(D:ℝ) ≤ d) (hm : 0 < m) :
    1/(D:ℝ) ≤ (encode D x d m).step D := by
  have hp : (0:ℝ) < D := by exact_mod_cast hd
  have hn : (0:ℝ) < m := by exact_mod_cast hm
  have hh := Nat.cast_le (α := ℝ) |>.mpr (encode_length (m := m) hd hx hw)
  rw [Code.step,← sub_div]
  change _ ≤ _ / (m:ℝ)
  rw [le_div_iff₀ hn,div_mul_eq_mul_div,div_le_div_iff_of_pos_right hp]
  push_cast at hh
  linarith

theorem encode_knot (hd : 0 < D) (hx : 0 ≤ x) (hw : 0 ≤ d) (hm : 0 < m) (hi : i ≤ m) :
    x + i*d - (encode D x d m).knot D i ∈ Ico (0:ℝ) (1/D) := by
  have hn : (0:ℝ) < m := by exact_mod_cast hm
  have hi' : (i:ℝ) ≤ m := by exact_mod_cast hi
  have hl := floor_window hd hx
  have hr := floor_window hd (show 0 ≤ x+m*d by positivity)
  let a := x - (⌊x*D⌋₊:ℝ)/D
  let b := x + m*d - (⌊(x+m*d)*D⌋₊:ℝ)/D
  have eq : x + i*d - (encode D x d m).knot D i =
      (((m:ℝ)-i)*a+i*b)/m := by
    simp only [Code.knot,Code.step,encode,a,b]
    field_simp
    ring
  rw [eq]
  have ha : 0 ≤ a := hl.1
  have hb : 0 ≤ b := hr.1
  have hc := sub_nonneg.mpr hi'
  refine ⟨by positivity, (div_lt_iff₀ hn).mpr ?_⟩
  let t := max a b
  have ht : t < 1/(D:ℝ) := max_lt hl.2 hr.2
  calc
    _ ≤ ((m:ℝ)-i)*t+i*t := add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hc)
          (mul_le_mul_of_nonneg_left (le_max_right _ _) (Nat.cast_nonneg _))
    _ = t*m := by ring
    _ < _ := mul_lt_mul_of_pos_right ht hn

theorem encode_order (hle : x+m*d ≤ y) (d' : ℝ) (m' : ℕ) :
    (encode D x d m).r ≤ (encode D y d' m').l :=
  Nat.floor_mono (mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg _))

end OracleCount.PseudoRegular
