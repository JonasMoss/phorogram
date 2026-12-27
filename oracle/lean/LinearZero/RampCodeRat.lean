module

public import LinearZero.RampCodeCore

@[expose] public section
namespace LinearZero.GridPath.Meter.Serial.Code
attribute [local simp] Op.eval

/-! Signed values use the sign as a control bit. All magnitude arithmetic
is issued to the unsigned backend. Proof fields are erased. -/

def diff (a b : ℕ) : P ℤ := do
  if ← lt a b then return -((← issue .sub b a) : ℤ)
  else return ((← issue .sub a b) : ℤ)

@[simp] theorem diff_out (a b : ℕ) : out (diff a b) = (a:ℤ)-b := by
  simp -implicitDefEqProofs [diff]; split <;> simp <;> omega

def iadd (a b : ℤ) : P ℤ := do
  diff (← issue .add a.toNat b.toNat) (← issue .add (-a).toNat (-b).toNat)

@[simp] theorem iadd_out (a b : ℤ) : out (iadd a b) = a+b := by
  simp -implicitDefEqProofs [iadd]; omega

def imul (a b : ℤ) : P ℤ := do
  let x := (← issue .mul a.natAbs b.natAbs)
  return if decide (a < 0) ^^ decide (b < 0) then -(x:ℤ) else (x:ℤ)

@[simp] theorem imul_out (a b : ℤ) : out (imul a b) = a*b := by
  by_cases ha : a < 0 <;> by_cases hb : b < 0 <;>
    simp -implicitDefEqProofs [imul,abs_of_neg,abs_of_nonneg,le_of_not_gt, *]

def ilt (a b : ℤ) : P Bool := do
  lt (← issue .add a.toNat (-b).toNat) (← issue .add b.toNat (-a).toNat)

@[simp] theorem ilt_out (a b : ℤ) : out (ilt a b) = decide (a < b) := by
  simp -implicitDefEqProofs [ilt]; omega

def quotient (a b : ℕ) : P ℕ := do
  let flag ← certify (lt 0 b) (lt_out 0 b)
  if h : flag.val = true then
    issue .div a b (show 0 < b from of_decide_eq_true (flag.property.symm.trans h))
  else pure 0

@[simp] theorem quotient_out (a b : ℕ) : out (quotient a b) = a/b := by
  simp -implicitDefEqProofs only [quotient,out_bind,out_certify]
  split
  · rfl
  · rename_i h
    have he : b = 0 := by simp at h; omega
    simp -implicitDefEqProofs [he]

def reduced (a : ℤ) (b : ℕ) : P (ℤ × ℕ) := do
  if ← lt b 1 then return (0,1)
  let g ← issue .gcd b a.natAbs
  let p ← quotient a.natAbs g
  let q ← quotient b g
  return (if a < 0 then -(p:ℤ) else (p:ℤ),q)

theorem reduced_out (a : ℤ) (b : ℕ) :
    out (reduced a b) = ((mkRat a b).num,(mkRat a b).den) := by
  by_cases hb : b = 0
  · simp -implicitDefEqProofs [reduced,hb]
  have hg := Nat.gcd_pos_of_pos_left a.natAbs (Nat.pos_of_ne_zero hb)
  have hd : ((b.gcd a.natAbs : ℕ):ℤ) ∣ a := Rat.normalize.dvd_num (Nat.gcd_comm ..)
  have he := Int.natAbs_ediv_of_dvd hd
  rw [Int.natAbs_natCast] at he
  have hm := Int.ediv_mul_cancel hd
  have hgp : 0 < ((b.gcd a.natAbs : ℕ):ℤ) := by exact_mod_cast hg
  simp -implicitDefEqProofs only [reduced,lt_out,decide_eq_true_eq,Nat.lt_one_iff,hb,ite_false,out_bind,issue_out,Op.eval,Rat.num_mkRat,Rat.den_mkRat]
  simp -implicitDefEqProofs only [quotient_out,out_pure,Prod.mk.injEq,and_true,← he]
  split
  · have hn : a / (b.gcd a.natAbs : ℤ) < 0 := by
      by_contra! hh
      have := mul_nonneg hh hgp.le
      omega
    rw [Int.natCast_natAbs,abs_of_neg hn,neg_neg]
  · rw [Int.natCast_natAbs,abs_of_nonneg (Int.ediv_nonneg (by omega) hgp.le)]

def assemble {q : ℚ} (p : {z : ℤ × ℕ // z = (q.num,q.den)}) : ℚ :=
  ⟨p.val.1,p.val.2,by rw [p.property]; exact q.den_nz,
    by rw [p.property]; exact q.reduced⟩

def norm (a : ℤ) (b : ℕ) : P ℚ :=
  assemble (q := mkRat a b) <$> certify (reduced a b) (reduced_out a b)

@[simp] theorem norm_out (a : ℤ) (b : ℕ) : out (norm a b) = mkRat a b := by
  simp -implicitDefEqProofs only [norm,out_map,out_certify]; rfl

def frac (a b : ℤ) := if b < 0 then norm (-a) b.natAbs else norm a b.natAbs

@[simp] theorem frac_out (a b : ℤ) : out (frac a b) = Rat.divInt a b := by
  unfold frac
  split
  · rename_i h
    rw [norm_out,← Rat.divInt_ofNat,Int.natCast_natAbs,abs_of_neg h,Rat.divInt_neg,neg_neg]
  · rename_i h
    rw [norm_out,← Rat.divInt_ofNat,Int.natCast_natAbs,abs_of_nonneg (le_of_not_gt h)]

def add (a b : ℚ) : P ℚ := do
  norm (← iadd (← imul a.num b.den) (← imul b.num a.den)) (← issue .mul a.den b.den)
def sub (a b : ℚ) := add a (-b)
def mul (a b : ℚ) : P ℚ := do norm (← imul a.num b.num) (← issue .mul a.den b.den)
def div (a b : ℚ) : P ℚ := do frac (← imul a.num b.den) (← imul a.den b.num)
def less (a b : ℚ) : P Bool := do ilt (← imul a.num b.den) (← imul b.num a.den)
def le (a b : ℚ) : P Bool := do return !(← less b a)

@[simp] theorem add_out (a b : ℚ) : out (add a b) = a+b := by simp -implicitDefEqProofs [add,← Rat.add_def']
@[simp] theorem sub_out (a b : ℚ) : out (sub a b) = a-b := by simp -implicitDefEqProofs [sub,sub_eq_add_neg]
@[simp] theorem mul_out (a b : ℚ) : out (mul a b) = a*b := by simp -implicitDefEqProofs [mul,← Rat.mul_def']
@[simp] theorem div_out (a b : ℚ) : out (div a b) = a/b := by simp -implicitDefEqProofs [div,← Rat.div_def']
@[simp] theorem less_out (a b : ℚ) : out (less a b) = decide (a < b) := by
  simp -implicitDefEqProofs [less,Rat.lt_iff]
@[simp] theorem le_out (a b : ℚ) : out (le a b) = decide (a ≤ b) := by apply Bool.eq_iff_iff.mpr; simp -implicitDefEqProofs [le]

def rootQ (a : ℚ) := issue .sqrtDiv a.num.toNat a.den a.den_pos
def floorQ (a : ℚ) := issue .div a.num.toNat a.den a.den_pos

theorem floor_eq (a : ℚ) : ⌊a⌋₊ = a.num.toNat / a.den := by
  by_cases h : 0 ≤ a
  · rw [← Rat.natFloor_natCast_div_natCast,← Int.cast_natCast,
      Int.toNat_of_nonneg (Rat.num_nonneg.mpr h),Rat.num_div_den]
  have hn : a.num < 0 := lt_of_not_ge (fun e => h (Rat.num_nonneg.mp e))
  rw [Nat.floor_of_nonpos (le_of_not_ge h),Int.toNat_of_nonpos hn.le,Nat.zero_div]

@[simp] theorem rootQ_out (a : ℚ) : out (rootQ a) = Nat.sqrt ⌊a⌋₊ := by rw [floor_eq]; rfl
@[simp] theorem floorQ_out (a : ℚ) : out (floorQ a) = ⌊a⌋₊ := (floor_eq a).symm

end LinearZero.GridPath.Meter.Serial.Code
