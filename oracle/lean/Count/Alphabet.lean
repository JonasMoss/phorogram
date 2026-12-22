module

public import Count.Entropy
public import Mathlib.Data.Int.Interval
public import Mathlib.MeasureTheory.Function.Floor

/-! A finite alphabet of depth, cell index and two rounded values.
Unused codes only enlarge the catalogue, so the cardinality estimate
needs no additional assumptions about the selected cells. -/

open Real
noncomputable section
@[expose] public section
namespace OracleCount

def gridCap (R y : ℝ) (j : ℕ) : ℕ := ⌈8*R*(y+1)*(2:ℝ)^j⌉₊

abbrev SignedCode (R y : ℝ) (j : ℕ) :=
  ↥(Finset.Icc (-(gridCap R y j : ℤ)) (gridCap R y j : ℤ))

abbrev Letter (R y : ℝ) (j : ℕ) :=
  Fin (2*j+6) × Fin (2^(2*j+5)) × SignedCode R y j × SignedCode R y j

abbrev ListCode (R y : ℝ) (j k : ℕ) := Fin k → Letter R y j

def decodeFine (j : ℕ) (z : ℤ) := (z : ℝ) * ((1/2:ℝ)^j / 8)

def decodeCoarse (j : ℕ) (z : ℤ) := (z : ℝ) * ((1/2:ℝ)^j / 4)

variable {R y : ℝ} {j : ℕ}

def Letter.depth (l : Letter R y j) : ℕ := l.1.val

def Letter.index (l : Letter R y j) : ℕ := l.2.1.val

def Letter.fine (l : Letter R y j) : ℝ := decodeFine j l.2.2.1.val

def Letter.coarse (l : Letter R y j) : ℝ := decodeCoarse j l.2.2.2.val

lemma signedCode_mem {z : ℤ} (hz : |decodeFine j z| ≤ R*(y+1)) :
    z ∈ Finset.Icc (-(gridCap R y j : ℤ)) (gridCap R y j : ℤ) := by
  have h : |(z:ℝ)| ≤ (gridCap R y j : ℝ) := by
    calc
      _ = |decodeFine j z| * 8 * 2^j := by
        rw [decodeFine, abs_mul, abs_of_pos (by positivity : 0 < (1/2:ℝ)^j / 8), one_div_pow]
        field_simp
      _ ≤ R * (y+1) * 8 * 2^j := by gcongr
      _ = 8 * R * (y+1) * 2^j := by ring
      _ ≤ _ := Nat.le_ceil _
  apply Finset.mem_Icc.mpr
  exact_mod_cast abs_le.mp h

/-- The deepest permitted scale is included since the width lower bound
is non-strict. Coarse values have twice the mesh of fine ones. -/
theorem exists_letter {d k : ℕ} {z w : ℤ} (hd : d ≤ 2*j+5) (hk : k < 2^d)
    (hz : |decodeFine j z| ≤ R*(y+1)) (hw : |decodeCoarse j w| ≤ R*(y+1)) :
    ∃ l : Letter R y j, l.depth = d ∧ l.index = k ∧ l.fine = decodeFine j z ∧
      l.coarse = decodeCoarse j w := by
  have hw' : |decodeFine j w| ≤ R*(y+1) := by
    rw [show decodeCoarse j w = 2 * decodeFine j w by unfold decodeCoarse decodeFine; ring,
      abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)] at hw
    linarith [abs_nonneg (decodeFine j w)]
  exact ⟨(⟨d, by omega⟩, ⟨k, hk.trans_le (Nat.pow_le_pow_right (by decide) hd)⟩,
    ⟨z, signedCode_mem hz⟩, ⟨w, signedCode_mem hw'⟩), rfl, rfl, rfl, rfl⟩

theorem signedCode_card (R y : ℝ) (j : ℕ) :
    Fintype.card (SignedCode R y j) = 2 * gridCap R y j + 1 := by
  unfold SignedCode
  rw [Fintype.card_coe, Int.card_Icc]
  omega

private lemma two_pow_le_exp (j : ℕ) : (2:ℝ)^j ≤ exp j := by
  have hr : exp (j:ℝ) = exp 1 ^ j := by
    simp
  rw [hr]
  exact pow_le_pow_left₀ (by norm_num) (by linarith [add_one_le_exp 1]) _

lemma signedCode_card_le (hR : 0 ≤ R) (hy : 1 ≤ y) (j : ℕ) :
    (Fintype.card (SignedCode R y j):ℝ) ≤ exp (16*R + 3 + y + j) := by
  have hy' : 0 < y := by linarith
  rw [signedCode_card]
  push_cast
  have hcap : (gridCap R y j : ℝ) < 8*R*(y+1)*(2:ℝ)^j + 1 := Nat.ceil_lt_add_one (by positivity)
  have hpow : (1:ℝ) ≤ (y+1)*2^j := one_le_mul_of_one_le_of_one_le (by linarith)
    (one_le_pow₀ (by norm_num))
  calc
    _ ≤ (16*R + 3)*(y+1)*2^j := by linarith only [hcap, hpow]
    _ ≤ exp (16*R+3) * exp y * exp j := by
      exact mul_le_mul
        (mul_le_mul (by linarith [add_one_le_exp (16*R+3)]) (add_one_le_exp _) (by positivity)
          (exp_pos _).le) (two_pow_le_exp j) (by positivity) (by positivity)
    _ = _ := by rw [exp_add (16*R + 3 + y), exp_add (16*R + 3) y]

theorem letter_card (hR : 0 ≤ R) (hy : 1 ≤ y) (j : ℕ) :
    (Fintype.card (Letter R y j):ℝ) ≤ exp ((32*R+17) * (y+j+1)) := by
  unfold Letter
  simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
  have h₁ : ((2*j+6:ℕ) : ℝ) ≤ exp ((2*j+6:ℕ) : ℝ) := by
    linarith [add_one_le_exp ((2*j+6:ℕ):ℝ)]
  have h₂ : ((2^(2*j+5):ℕ) : ℝ) ≤ exp ((2*j+5:ℕ) : ℝ) := by
    rw [Nat.cast_pow, Nat.cast_ofNat]
    exact two_pow_le_exp _
  have hs := signedCode_card_le hR hy j
  have hss := mul_le_mul hs hs (by positivity) (exp_pos _).le
  apply le_trans (mul_le_mul h₁ (mul_le_mul h₂ hss (by positivity) (exp_pos _).le)
    (by positivity) (exp_pos _).le)
  simp only [← exp_add]
  apply exp_le_exp.mpr
  push_cast
  nlinarith [show 0 ≤ R * j by positivity, show 0 ≤ R * y by
    exact mul_nonneg hR (by linarith)]

/-- A catalogue can keep every ordered tuple of letters, without enforcing
disjointness or distinctness for the purpose of the counting bound. -/
theorem listCode_card (hR : 0 ≤ R) (hy : 1 ≤ y) (j k : ℕ) :
    (Fintype.card (ListCode R y j k):ℝ) ≤ exp ((32*R+17) * (k+1:ℝ) * (y+j+1)) := by
  unfold ListCode
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  refine (pow_le_pow_left₀ (by positivity) (letter_card hR hy j) k).trans ?_
  rw [← exp_natCast_mul, exp_le_exp]
  have hy' : 0 < y := by linarith
  linarith only [show 0 ≤ (32 * R + 17) * (y + j + 1) by positivity]

end OracleCount
