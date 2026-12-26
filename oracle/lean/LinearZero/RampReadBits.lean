module

public import LinearZero.RampGapResult
public import LinearZero.RampApproxGrid
public import LinearZero.RampBoxQ

/-!
# Reading a binary sample for the ramp test

Round zero reads an explicit prefix of each observation. A subsequent
round appends a single digit. One dyadic tolerance suffices for both
the input error and the accuracy of each reduced loss.
-/

@[expose] public section
namespace LinearZero.Adaptive
open GapIntegral FreeCuts

variable {n j : ℕ}

/-- The required number of digits after the binary point. -/
def bits (n j : ℕ) := 58 + Nat.clog 2 (n^26) + j

def stepDen (n j : ℕ) := 327680000 * n^14 * 2^j
def stepQ (n j : ℕ) : ℚ := 1 / (stepDen n j : ℚ)
def gapQ (n j : ℕ) : ℚ := stepQ n j / (160000 * (n:ℚ)^9)
def tol (b : ℕ) : ℚ := 1 / (2:ℚ)^b

/-- The common denominator of the dyadic centres and both probes. -/
def denom (n j : ℕ) := 2^bits n j * stepDen n j

def centre (b : ℕ) (w : Fin n → ℕ) (i : Fin n) := (w i : ℚ) / 2^b

def shift (Y : Fin n → ℚ) (i : Fin n) (s : ℚ) :=
  Function.update Y i (Y i + s)

/-- Left endpoint of the binary interval containing the input. -/
noncomputable def digits (X : Fin n → ℝ) (b : ℕ) (i : Fin n) :=
  ⌊X i * (2:ℝ)^b⌋₊

noncomputable def sample (X : Fin n → ℝ) (j : ℕ) :=
  centre (bits n j) (digits X (bits n j))

theorem bits_le (n j : ℕ) : bits n j ≤ 58 + 26 * Nat.clog 2 n + j := by
  have h := Nat.le_pow_clog (by decide : 1 < 2) n
  have hh : n^26 ≤ 2^(26 * Nat.clog 2 n) := by
    rw [mul_comm, pow_mul]
    exact Nat.pow_le_pow_left h _
  unfold bits
  exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.clog_le_of_le_pow hh) _) _

theorem radius_size (n j : ℕ) :
    214748364800000000 * n^26 * 2^j ≤ 2^bits n j := by
  rw [bits, pow_add, pow_add]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (by norm_num)
    (Nat.le_pow_clog (by decide : 1 < 2) _))

theorem denom_le (hn : 0 < n) (j : ℕ) : denom n j ≤ 2^(2 * bits n j) := by
  rw [denom, two_mul, pow_add]
  have h := Nat.one_le_iff_ne_zero.mpr hn.ne'
  refine Nat.mul_le_mul_left _ (le_trans ?_ (radius_size n j))
  unfold stepDen
  gcongr <;> norm_num

theorem step_real (hn : 0 < n) (j : ℕ) :
    (stepQ n j : ℝ) = probe n (forceScale n) j := by
  unfold stepQ stepDen probe forceScale
  push_cast
  rw [div_pow, one_pow]
  field_simp
  ring

theorem gap_real (hn : 0 < n) (j : ℕ) :
    (gapQ n j : ℝ) = forceScale n * probe n (forceScale n) j / 16 := by
  simp only [gapQ, Rat.cast_div, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_pow,
    Rat.cast_natCast, step_real hn]
  unfold forceScale
  ring

@[simp] theorem tol_real (b : ℕ) : (tol b : ℝ) = 1 / (2:ℝ)^b := by
  simp [tol]

theorem radius_eq (hn : 0 < n) (j : ℕ) :
    (gapQ n j : ℝ)/(16*(256*(n:ℝ)^3)) = 1 / (214748364800000000 * (n:ℝ)^26 * 2^j) := by
  unfold gapQ stepQ stepDen
  push_cast
  field_simp
  ring

theorem tol_le_radius (hn : 0 < n) (j : ℕ) :
    (tol (bits n j) : ℝ) ≤ (gapQ n j : ℝ)/(16*(256*(n:ℝ)^3)) := by
  rw [tol_real, radius_eq hn]
  exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast radius_size n j)

theorem tol_le_gap (hn : 0 < n) (j : ℕ) :
    (tol (bits n j) : ℝ) ≤ (gapQ n j : ℝ)/8 := by
  have h : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h3 : (1:ℝ) ≤ (n:ℝ)^3 := one_le_pow₀ h
  refine (tol_le_radius hn j).trans ?_
  have hg : 0 ≤ (gapQ n j : ℝ) := by unfold gapQ stepQ; positivity
  exact div_le_div_of_nonneg_left hg (by norm_num) (by linarith)

variable {X : Fin n → ℝ}

theorem digits_lt (inside : ∀ i, X i ∈ Set.Ioo (0:ℝ) 1) (b : ℕ) (i : Fin n) :
    digits X b i < 2^b := by
  unfold digits
  rw [Nat.floor_lt (by have := (inside i).1; positivity)]
  push_cast
  exact mul_lt_of_lt_one_left (by positivity) (inside i).2

/-- Each prefix extends by a single bit, also for terminating expansions. -/
theorem next_digit (inside : ∀ i, X i ∈ Set.Ioo (0:ℝ) 1) (b : ℕ) (i : Fin n) :
    digits X (b+1) i = 2 * digits X b i ∨ digits X (b+1) i = 2 * digits X b i + 1 := by
  have hx := (inside i).1
  have sandwich (k : ℕ) : (digits X k i : ℝ) ≤ X i * 2^k ∧
      X i * 2^k < (digits X k i : ℝ) + 1 :=
    ⟨Nat.floor_le (by positivity), Nat.lt_floor_add_one _⟩
  have h := sandwich (b+1)
  rw [pow_succ] at h
  have h₁ : 2 * digits X b i ≤ digits X (b+1) i := by
    by_contra! h'
    have h'' : (digits X (b+1) i : ℝ) + 1 ≤ 2 * (digits X b i : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt h'
    linarith [(sandwich b).1]
  have h₂ : digits X (b+1) i < 2 * digits X b i + 2 := by
    have h' : (digits X (b+1) i : ℝ) < 2 * (digits X b i : ℝ) + 2 := by
      linarith [(sandwich b).2]
    exact_mod_cast h'
  omega

theorem sample_error (hn : 0 < n) (inside : ∀ i, X i ∈ Set.Ioo (0:ℝ) 1) (j : ℕ)
    (i : Fin n) :
    |(sample X j i : ℝ) - X i| ≤ (gapQ n j : ℝ)/(16*(256*(n:ℝ)^3)) := by
  refine le_trans ?_ (tol_le_radius hn j)
  rw [tol_real, sample, centre]
  push_cast
  have hx := (inside i).1
  have lo : (digits X (bits n j) i : ℝ) ≤ X i * 2^bits n j := Nat.floor_le (by positivity)
  have hi : X i * 2^bits n j < (digits X (bits n j) i : ℝ) + 1 := Nat.lt_floor_add_one _
  rw [abs_of_nonpos (sub_nonpos.mpr ((div_le_iff₀ (by positivity)).mpr lo))]
  field_simp
  linarith

theorem real_shift (Y : Fin n → ℚ) (i : Fin n) (s : ℚ) :
    Scan.Q.real (shift Y i s) = shiftAt (Scan.Q.real Y) i (s:ℝ) := by
  funext k
  by_cases h : k = i <;> simp [Scan.Q.real, shift, shiftAt, h]

theorem stepDen_pos (hn : 0 < n) (j : ℕ) : 0 < stepDen n j := by
  unfold stepDen
  positivity

theorem denom_pos (hn : 0 < n) (j : ℕ) : 0 < denom n j :=
  Nat.mul_pos (by positivity) (stepDen_pos hn j)

/-- The integer data sent to the loss solver share one denominator.
No clipping is needed if the spacing check has passed. -/
theorem query_grid (hn : 0 < n) (w : Fin n → ℕ) (i : Fin n)
    {s : ℚ} (hs : s = 0 ∨ s = stepQ n j ∨ s = -stepQ n j)
    (k : Fin n) :
    ∃ z : ℤ, shift (centre (bits n j) w) i s k * denom n j = z := by
  have hd : (stepDen n j : ℚ) ≠ 0 := by exact_mod_cast (stepDen_pos hn j).ne'
  have h (l : Fin n) : centre (bits n j) w l * denom n j = ((w l * stepDen n j : ℕ) : ℚ) := by
    unfold centre denom
    push_cast
    field_simp
  have ht : stepQ n j * denom n j = (2:ℚ)^bits n j := by
    unfold stepQ denom
    push_cast
    field_simp
  by_cases eq : k = i
  · subst k
    rw [shift, Function.update_self, add_mul, h]
    rcases hs with rfl|rfl|rfl
    · exact ⟨↑(w i * stepDen n j), by simp⟩
    · exact ⟨↑(w i * stepDen n j) + 2^bits n j, by rw [ht]; push_cast; rfl⟩
    · exact ⟨↑(w i * stepDen n j) - 2^bits n j, by rw [neg_mul,ht]; push_cast; ring⟩
  rw [shift, Function.update_of_ne eq, h]
  exact ⟨↑(w k * stepDen n j), by simp⟩

end LinearZero.Adaptive
