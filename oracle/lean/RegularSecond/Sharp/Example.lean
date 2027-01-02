module

public import RegularSecond.Sharp.Eventual

/-! # The density

Threshold θ₀ and order θ < θ₀. With d = θ₀ - θ, bump j has mass of order $(j+1)^{-(1+θ₀-d/2)}$,
width $(j+1)^{-(2θ₀-d/2)}$ and place $2^{e_j}$, $e_j≈(j+1)^{1+d}$. -/

open MeasureTheory Set Filter Real
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond

variable {t d : ℝ}

/-- The masses before normalization, with t for θ₀. -/
def rawMass (t d : ℝ) (j : ℕ) : ℝ := ((j:ℝ) + 1) ^ (-(1 + t - d / 2))

def rawTotal (t d : ℝ) : ℝ := ∑' j, rawMass t d j

def width (t d : ℝ) (j : ℕ) : ℝ := ((j:ℝ) + 1) ^ (-(2 * t - d / 2))

def place (d : ℝ) (j : ℕ) : ℕ := (j + 1) * ⌈((j:ℝ) + 1) ^ d⌉₊

theorem summable_shift {s : ℝ} (hs : s < -1) : Summable fun j : ℕ => ((j:ℝ) + 1) ^ s := by
  have h := (summable_nat_add_iff 1).mpr (summable_nat_rpow.mpr hs)
  exact h.congr fun j => by push_cast; rfl

theorem rawMass_pos (t d : ℝ) (j : ℕ) : 0 < rawMass t d j := by unfold rawMass; positivity

theorem width_pos (t d : ℝ) (j : ℕ) : 0 < width t d j := by unfold width; positivity

theorem summable_rawMass (hd : 0 < d) (hdt : d < t) : Summable (rawMass t d) :=
  summable_shift (by linarith)

theorem one_le_total (hd : 0 < d) (hdt : d < t) : 1 ≤ rawTotal t d := by
  have h := (summable_rawMass hd hdt).le_tsum 0 fun j _ => (rawMass_pos t d j).le
  have h0 : rawMass t d 0 = 1 := by simp [rawMass]
  rwa [h0] at h

theorem mass_le_raw (hd : 0 < d) (hdt : d < t) (j : ℕ) :
    rawMass t d j / rawTotal t d ≤ rawMass t d j :=
  div_le_self (rawMass_pos t d j).le (one_le_total hd hdt)

theorem place_lt (d : ℝ) (hd : 0 < d) {i j : ℕ} (hij : i < j) :
    place d i + ⌈((j:ℝ) + 1) ^ d⌉₊ ≤ place d j := by
  have h1 : ⌈((i:ℝ) + 1) ^ d⌉₊ ≤ ⌈((j:ℝ) + 1) ^ d⌉₊ := by
    refine Nat.ceil_mono (rpow_le_rpow (by positivity) ?_ hd.le)
    have : (i:ℝ) ≤ j := by exact_mod_cast hij.le
    linarith
  unfold place
  calc _ ≤ j * ⌈((j:ℝ) + 1) ^ d⌉₊ + ⌈((j:ℝ) + 1) ^ d⌉₊ :=
        Nat.add_le_add_right (Nat.mul_le_mul hij h1) _
    _ = _ := by ring

theorem pow_rpow {x : ℝ} (hx : 0 < x) (s : ℝ) (k : ℕ) : (x ^ s) ^ k = x ^ (s * k) := by
  rw [rpow_mul hx.le, rpow_natCast]

def exampleLayout (hd : 0 < d) (hdt : d < t) (ht : t ≤ 1/4) : Layout where
  p j := rawMass t d j / rawTotal t d
  w := width t d
  e := place d
  p_pos j := div_pos (rawMass_pos t d j) (zero_lt_one.trans_le (one_le_total hd hdt))
  w_pos := width_pos t d
  w_le j := rpow_le_one_of_one_le_of_nonpos (by linarith [(Nat.cast_nonneg j : (0:ℝ) ≤ j)])
    (by linarith)
  p_le j := by
    refine (mass_le_raw hd hdt j).trans ?_
    rw [width, pow_rpow (by positivity)]
    refine rpow_le_rpow_of_exponent_le (by linarith [(Nat.cast_nonneg j : (0:ℝ) ≤ j)]) ?_
    push_cast; linarith
  mass := by
    have h := (summable_rawMass hd hdt).hasSum.div_const (rawTotal t d)
    rwa [show ∑' j, rawMass t d j = rawTotal t d from rfl,
      div_self (zero_lt_one.trans_le (one_le_total hd hdt)).ne'] at h
  e_zero := by simp [place]
  e_mono i j hij := by
    have h1 := place_lt d hd hij
    have h2 : 0 < ⌈((j:ℝ) + 1) ^ d⌉₊ := Nat.ceil_pos.mpr (by positivity)
    omega
  slope := by
    refine Summable.of_nonneg_of_le (fun j => ?_) (fun j => ?_)
      (summable_shift (s := -(1 + d / 2)) (by linarith))
    · have := width_pos t d j
      positivity
    · have hj : (0:ℝ) < (j:ℝ) + 1 := by positivity
      have h1 := pow_le_pow_left₀ (div_pos (rawMass_pos t d j)
        (zero_lt_one.trans_le (one_le_total hd hdt))).le (mass_le_raw hd hdt j) 2
      refine (div_le_div_of_nonneg_right h1 (pow_pos (width_pos t d j) 3).le).trans ?_
      rw [width, rawMass, pow_rpow hj, pow_rpow hj, ← rpow_sub hj]
      refine rpow_le_rpow_of_exponent_le (by linarith [(Nat.cast_nonneg j : (0:ℝ) ≤ j)]) ?_
      push_cast; linarith

theorem example_growth (hd : 0 < d) (hdt : d < t) (ht : t ≤ 1/4) :
    (exampleLayout hd hdt ht).Growth (1 / rawTotal t d) (d / 4) d where
  c_pos := one_div_pos.mpr (zero_lt_one.trans_le (one_le_total hd hdt))
  γ_pos := by linarith
  γ_lt := by linarith
  δ_pos := hd
  gap i j hij := by
    have h1 : (place d i : ℝ) + ⌈((j:ℝ) + 1) ^ d⌉₊ ≤ place d j := by
      exact_mod_cast place_lt d hd hij
    have h2 : (j:ℝ) ^ d ≤ ((j:ℝ) + 1) ^ d :=
      rpow_le_rpow (Nat.cast_nonneg j) (by linarith) hd.le
    have h3 := Nat.le_ceil (((j:ℝ) + 1) ^ d)
    change (place d i : ℝ) + _ ≤ place d j
    linarith
  noise j := by
    have hj : (0:ℝ) < (j:ℝ) + 1 := by positivity
    refine le_of_eq ?_
    change _ = rawMass t d j / rawTotal t d / √(width t d j)
    rw [width, sqrt_eq_rpow, ← rpow_mul hj.le, div_right_comm, rawMass, ← rpow_sub hj,
      one_div_mul_eq_div]
    congr 2; ring
  w_ge j := by
    change _ ≤ width t d j
    rw [← rpow_neg_one, width]
    exact rpow_le_rpow_of_exponent_le (by linarith [(Nat.cast_nonneg j : (0:ℝ) ≤ j)])
      (by linarith)
  p_ge j := by
    have hT := zero_lt_one.trans_le (one_le_total hd hdt)
    change _ ≤ rawMass t d j / rawTotal t d
    rw [one_div_mul_eq_div, ← rpow_natCast, ← rpow_neg (by positivity), rawMass]
    refine div_le_div_of_nonneg_right (rpow_le_rpow_of_exponent_le
      (by linarith [(Nat.cast_nonneg j : (0:ℝ) ≤ j)]) ?_) hT.le
    push_cast; linarith

end OracleCount.RegularSecond
