module

public import LinearZero.RampCodeWidthCore

@[expose] public section
namespace LinearZero.GridPath.Meter.Serial.Code
namespace Width
open Adaptive Scan.Q
variable {α β : Type} {n b k j D : ℕ} {Y : Fin n → ℚ}


variable {W : ℕ}

def H (x : ℚ) := max x.num.natAbs.size x.den.size

theorem numH (x : ℚ) : x.num.natAbs.size ≤ H x := le_max_left ..
theorem denH (x : ℚ) : x.den.size ≤ H x := le_max_right ..
theorem negH (x : ℚ) : H (-x) = H x := by simp [H]
theorem castH (x : ℕ) : H x ≤ x.size+1 := by simp [H]

theorem mkH {a : ℤ} {b : ℕ} (h : 1 ≤ W) (ha : a.natAbs.size ≤ W) (hb : b.size ≤ W) :
    H (mkRat a b) ≤ W := by
  simp only [H,Rat.num_mkRat,Rat.den_mkRat]
  split
  · simpa using h
  · have hd : ((b.gcd a.natAbs : ℕ):ℤ) ∣ a := Rat.normalize.dvd_num (Nat.gcd_comm ..)
    rw [Int.natAbs_ediv_of_dvd hd]
    exact max_le ((Nat.size_le_size (Nat.div_le_self ..)).trans ha)
      ((Nat.size_le_size (Nat.div_le_self ..)).trans hb)

theorem fracH {a b : ℤ} (h : 1 ≤ W) (ha : a.natAbs.size ≤ W) (hb : b.natAbs.size ≤ W) :
    H (Rat.divInt a b) ≤ W := by
  rw [← frac_out]
  unfold frac
  split <;> rw [norm_out]
  · exact mkH h (by simpa using ha) hb
  · exact mkH h ha hb

theorem intAdd (a b : ℤ) : (a+b).natAbs.size ≤ max a.natAbs.size b.natAbs.size+1 :=
  (Nat.size_le_size (Int.natAbs_add_le a b)).trans (sizeAdd ..)

theorem crossH (x y : ℚ) : (x.num * y.den).natAbs.size ≤ H x+H y := by
  exact (intMul ..).trans (Nat.add_le_add (numH x) (by simpa using denH y))

theorem crossSum (x y : ℚ) :
    (x.num*y.den+y.num*x.den).natAbs.size ≤ H x+H y+1 := by
  refine (intAdd ..).trans (Nat.succ_le_succ (max_le (crossH ..) ?_))
  rw [add_comm]; exact crossH ..

theorem productDen (x y : ℚ) : (x.den*y.den).size ≤ H x+H y :=
  (sizeMul ..).trans (Nat.add_le_add (denH _) (denH _))

theorem addH (x y : ℚ) : H (x+y) ≤ H x+H y+1 := by
  rw [Rat.add_def']
  exact mkH (by omega) (crossSum ..) ((productDen ..).trans (Nat.le_succ _))

theorem subH (x y : ℚ) : H (x-y) ≤ H x+H y+1 := by
  simpa only [sub_eq_add_neg,negH] using addH x (-y)

theorem mulH (x y : ℚ) : H (x*y) ≤ H x+H y+1 := by
  rw [Rat.mul_def']
  exact mkH (by omega) (((intMul ..).trans (Nat.add_le_add (numH _) (numH _))).trans
    (Nat.le_succ _)) ((productDen ..).trans (Nat.le_succ _))

theorem divH (x y : ℚ) : H (x/y) ≤ H x+H y+1 := by
  rw [Rat.div_def']
  refine fracH (by omega) ((crossH ..).trans (Nat.le_succ _)) ?_
  rw [mul_comm]
  have := crossH y x
  omega

theorem crossW {x y : ℚ} (h : H x+H y+1 ≤ W) : Fits W (imul x.num y.den) := by
  rw [imulW,Int.natAbs_natCast]
  have := numH x
  have := denH y
  omega

theorem lessW {x y : ℚ} (h : H x+H y+1 ≤ W) : Fits W (less x y) := by
  simp only [less,bindW,imul_out]
  refine ⟨crossW h,crossW (by omega),iltW ?_⟩
  have := crossH x y
  have := crossH y x
  omega

theorem leW {x y : ℚ} (h : H x+H y+1 ≤ W) : Fits W (le x y) := by
  simp only [le,bindW,pureW,and_true]
  exact lessW (by omega)

theorem addW {x y : ℚ} (h : H x+H y+1 ≤ W) : Fits W (add x y) := by
  simp -implicitDefEqProofs only [add,bindW,imul_out,iadd_out,issueW,issue_out,Op.eval]
  have := crossH x y
  have := crossH y x
  have := denH x
  have := denH y
  exact ⟨crossW h,crossW (by omega),iaddW (by omega),⟨by omega,by omega⟩,
    normW (by omega) ((crossSum ..).trans h) ((productDen ..).trans (by omega))⟩

theorem subW {x y : ℚ} (h : H x+H y+1 ≤ W) : Fits W (sub x y) :=
  addW (x := x) (y := -y) (by rwa [negH])

theorem mulW {x y : ℚ} (h : H x+H y+1 ≤ W) : Fits W (mul x y) := by
  simp -implicitDefEqProofs only [mul,bindW,imulW,imul_out,issueW,issue_out,Op.eval]
  have := numH x
  have := numH y
  have := denH x
  have := denH y
  exact ⟨⟨by omega,by omega⟩,⟨by omega,by omega⟩,
    normW (by omega) ((intMul ..).trans (by omega)) ((productDen ..).trans (by omega))⟩

theorem divW {x y : ℚ} (h : H x+H y+1 ≤ W) : Fits W (div x y) := by
  simp only [div,bindW,imul_out]
  refine ⟨crossW h,?_,fracW (by omega) ((crossH ..).trans (by omega)) ?_⟩
  · rw [imulW,Int.natAbs_natCast]
    have := denH x
    have := numH y
    omega
  · rw [mul_comm]
    have := crossH y x
    omega

end Width
end LinearZero.GridPath.Meter.Serial.Code
