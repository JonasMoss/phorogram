module

public import LinearZero.RampCodeCountExpected

@[expose] public section
namespace LinearZero.GridPath.Meter.Serial.Code
namespace Width
open Adaptive Scan.Q
variable {α β : Type} {n b k j D : ℕ} {Y : Fin n → ℚ}


variable {W : ℕ}

def Fits (W : ℕ) (x : P α) := (tape x).width ≤ W+1

theorem Fits.mono {w : ℕ} {x : P α} (h : Fits w x) (hw : w ≤ W) : Fits W x :=
  Nat.le_trans h (Nat.succ_le_succ hw)

theorem bindW {x : P α} {f : α → P β} :
    Fits W (x >>= f) ↔ Fits W x ∧ Fits W (f (out x)) := max_le_iff

theorem pureW (x : α) : Fits W (pure x) := Nat.succ_le_succ (Nat.zero_le _)
theorem mapW (x : P α) (f : α → β) : Fits W (f <$> x) ↔ Fits W x :=
  bindW.trans (and_iff_left (pureW _))
theorem certW (p : P α) {a : α} (h : out p = a) : Fits W (certify p h) ↔ Fits W p := Iff.rfl
theorem issueW (o : Op) (a b : ℕ) (h : o.domain b) :
    Fits W (issue o a b h) ↔ a.size ≤ W ∧ b.size ≤ W :=
  Nat.succ_le_succ_iff.trans max_le_iff

theorem ltW (a b : ℕ) : Fits W (lt a b) ↔ a.size ≤ W ∧ b.size ≤ W := by
  simp only [lt,bindW,issueW,pureW,and_true]

theorem diffW (a b : ℕ) : Fits W (diff a b) ↔ a.size ≤ W ∧ b.size ≤ W := by
  simp only [diff,bindW,ltW]
  split <;> simp only [bindW,pureW,issueW] <;> tauto

theorem sizeAdd (a b : ℕ) : (a+b).size ≤ max a.size b.size+1 := by
  apply Nat.size_le.mpr
  have ha := Nat.size_le.mp (le_max_left a.size b.size)
  have hb := Nat.size_le.mp (le_max_right a.size b.size)
  rw [pow_succ]
  omega

theorem sizeMul (a b : ℕ) : (a*b).size ≤ a.size+b.size := by
  apply Nat.size_le.mpr
  rw [pow_add]
  exact Nat.mul_lt_mul_of_lt_of_lt (Nat.lt_size_self a) (Nat.lt_size_self b)

theorem sizeInt (a : ℤ) : a.toNat.size ≤ a.natAbs.size := Nat.size_le_size (by omega)
theorem sizeNeg (a : ℤ) : (-a).toNat.size ≤ a.natAbs.size := Nat.size_le_size (by omega)
theorem intMul (a b : ℤ) : (a*b).natAbs.size ≤ a.natAbs.size+b.natAbs.size := by
  rw [Int.natAbs_mul]; exact sizeMul ..

theorem imulW (a b : ℤ) : Fits W (imul a b) ↔ a.natAbs.size ≤ W ∧ b.natAbs.size ≤ W := by
  simp only [imul,bindW,pureW,issueW,and_true]

theorem iaddW {a b : ℤ} (h : max a.natAbs.size b.natAbs.size+1 ≤ W) : Fits W (iadd a b) := by
  simp only [iadd,bindW,issueW,issue_out,Op.eval,diffW]
  have := sizeAdd a.toNat b.toNat
  have := sizeAdd (-a).toNat (-b).toNat
  have := sizeInt a
  have := sizeInt b
  have := sizeNeg a
  have := sizeNeg b
  omega

theorem iltW {a b : ℤ} (h : max a.natAbs.size b.natAbs.size+1 ≤ W) : Fits W (ilt a b) := by
  simp only [ilt,bindW,issueW,issue_out,Op.eval,ltW]
  have := sizeAdd a.toNat (-b).toNat
  have := sizeAdd b.toNat (-a).toNat
  have := sizeInt a
  have := sizeInt b
  have := sizeNeg a
  have := sizeNeg b
  omega

theorem quotientW {a b : ℕ} (ha : a.size ≤ W) (hb : b.size ≤ W) : Fits W (quotient a b) := by
  simp -implicitDefEqProofs only [quotient,bindW,certW,ltW]
  refine ⟨⟨Nat.zero_le _,hb⟩,?_⟩
  split
  · exact (issueW ..).mpr ⟨ha,hb⟩
  · exact pureW _

theorem normW {a : ℤ} {b : ℕ} (h : 1 ≤ W) (ha : a.natAbs.size ≤ W) (hb : b.size ≤ W) :
    Fits W (norm a b) := by
  simp -implicitDefEqProofs only [norm,mapW,certW,reduced,bindW,ltW]
  refine ⟨⟨hb,h⟩,?_⟩
  split
  · exact pureW _
  · simp only [bindW,issueW,issue_out,Op.eval]
    have hg : (b.gcd a.natAbs).size ≤ W := by
      by_cases h0 : b = 0
      · simpa [h0] using ha
      exact (Nat.size_le_size (Nat.gcd_le_left _ (Nat.pos_of_ne_zero h0))).trans hb
    exact ⟨⟨hb,ha⟩,quotientW ha hg,quotientW hb hg,pureW _⟩

theorem fracW {a b : ℤ} (h : 1 ≤ W) (ha : a.natAbs.size ≤ W) (hb : b.natAbs.size ≤ W) :
    Fits W (frac a b) := by
  unfold frac
  split
  · exact normW h (by simpa using ha) hb
  · exact normW h ha hb

end Width
end LinearZero.GridPath.Meter.Serial.Code
