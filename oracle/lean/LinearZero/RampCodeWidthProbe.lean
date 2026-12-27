module

public import LinearZero.RampCodeWidthPath

@[expose] public section
namespace LinearZero.GridPath.Meter.Serial.Code
namespace Width
open Adaptive Scan.Q
variable {α β : Type} {n b k j D : ℕ} {Y : Fin n → ℚ}


variable {W : ℕ}

open LossBits

theorem smallCost.mono {p : Cost} {w : ℕ} (hp : smallCost p w) (h : w ≤ W) :
    smallCost p W := ⟨hp.1.trans h,hp.2.trans h⟩

theorem smallCost.add {p q : Cost} {w : ℕ} (hp : smallCost p w) (hq : smallCost q w) :
    smallCost (p.add q) (2*w+1) := by
  have h1 := intMul p.num q.den
  have h2 := intMul q.num p.den
  simp only [Int.natAbs_natCast] at h1 h2
  unfold smallCost at hp hq
  exact ⟨(intAdd (p.num*q.den) (q.num*p.den)).trans (by omega),
    (sizeMul p.den q.den).trans (by omega)⟩

theorem probeW {G T w : ℕ} {c p m : Cost}
    (hc : smallCost c w) (hp : smallCost p w) (hm : smallCost m w)
    (hg : G.size ≤ w) (ht : T.size ≤ w) (hw : 4 ≤ w) :
    Fits (8*w+7) (probeP G T c p m) := by
  have h2 : (2:ℤ).natAbs.size = 2 := rfl
  have h8 : (8:ℤ).natAbs.size = 4 := rfl
  have hd : smallCost (twice c) (2*w+1) := by
    obtain ⟨ha,hb⟩ := hc
    exact ⟨(intMul 2 c.num).trans (by omega),hb.trans (by omega)⟩
  have ht' : smallCost ⟨2,T⟩ (2*w+1) := ⟨h2.le.trans (by omega),ht.trans (by omega)⟩
  have hg' : smallCost ⟨8,G⟩ (2*w+1) := ⟨h8.le.trans (by omega),hg.trans (by omega)⟩
  simp -implicitDefEqProofs only [probeP,bindW,imulW,imul_out,combine_out]
  exact ⟨⟨by omega,hc.1.trans (by omega)⟩,combineW hd ht' (by omega),
    combineW hp hm (by omega),combineW (hp.add hm) hg' (by omega),
    cheaperW ((hp.add hm).add hg') (hd.add ht') (by omega),pureW _⟩

def probeSize (n j : ℕ) := outputBits n (bits n j) (2*bits n j)+bits n j+4

theorem probeSize_le (n j : ℕ) : 8*probeSize n j+7 ≤ 512*(span n j)^2 := by
  unfold probeSize outputBits span
  grw [show n.size ≤ n from Nat.size_le.mpr Nat.lt_two_pow_self,Nat.log_le_self]
  ring_nf
  omega

theorem resultW (hn : 0 < n) (hy : Query Y (denom n j)) :
    smallCost (Cost.ofRat (out (solveP hn (bits n j) Y)).1) (probeSize n j) := by
  rw [solveP_out]
  have h := sized hn (generate hn) (bits n j) Y (2*bits n j) (denom n j)
    hy.pos (denom_le hn j) (aligned_of_dvd hy.grid)
  have ha := Nat.size_le_size h.num
  have hb := Nat.size_le_size h.den
  rw [Nat.size_pow] at ha hb
  exact ⟨ha.trans (by unfold probeSize; omega),hb.trans (by unfold probeSize; omega)⟩

theorem guardRoom (n j : ℕ) : 100*(n+bits n j+1) ≤ 512*(span n j)^2 := by
  unfold span
  ring_nf
  omega

theorem stepSize (n j : ℕ) : (stepDen n j).size ≤ 30+14*n+bits n j := by
  have hs : n.size ≤ n := Nat.size_le.mpr Nat.lt_two_pow_self
  have hp := (powW n 14 le_rfl).2
  have hc : Nat.size 327680000 = 29 := by decide
  unfold stepDen
  grw [sizeMul,sizeMul,hp,Nat.size_pow,hc,hs]
  unfold bits
  omega

theorem stepW (n j : ℕ) : Fits (512*(span n j)^2) (stepP n j) := by
  have := guardRoom n j
  have := (powW n 14 le_rfl).2
  have := sizeMul 327680000 (n^14)
  have : Nat.size 327680000 = 29 := by decide
  have : n.size ≤ n := Nat.size_le.mpr Nat.lt_two_pow_self
  have h2 : Nat.size 2 = 2 := rfl
  have : j ≤ bits n j := by unfold bits; omega
  simp only [stepP,bindW,issueW,issue_out,Op.eval,pow_out,Nat.size_pow]
  exact ⟨(powW _ _ (by omega)).1,⟨by omega,by omega⟩,(powW _ _ (by rw [h2]; omega)).1,
    by omega,by omega⟩

end Width
end LinearZero.GridPath.Meter.Serial.Code
