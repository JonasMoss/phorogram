module

public import LinearZero.RampCodeWidthRat

@[expose] public section
namespace LinearZero.GridPath.Meter.Serial.Code
namespace Width
open Adaptive Scan.Q
variable {α β : Type} {n b k j D : ℕ} {Y : Fin n → ℚ}


variable {W : ℕ}

open LossBits

theorem sizeSquare (a : ℕ) : (a^2).size ≤ a.size+a.size := by
  rw [sq]; exact sizeMul ..

theorem powW (a k : ℕ) (h : 1+k*a.size ≤ W) : Fits W (pow a k) ∧ (a^k).size ≤ W := by
  suffices Fits (1+k*a.size) (pow a k) ∧ (a^k).size ≤ 1+k*a.size from
    ⟨this.1.mono h,this.2.trans h⟩
  clear h
  induction k with
  | zero => simp [pow,pureW]
  | succ k ih =>
    simp only [pow,bindW,pow_out,issueW,Nat.succ_mul,pow_succ]
    have := sizeMul (a^k) a
    exact ⟨⟨ih.1.mono (by omega),by omega,by omega⟩,by omega⟩

def smallCost (p : Cost) (w : ℕ) := p.num.natAbs.size ≤ w ∧ p.den.size ≤ w

theorem combineW {p q : Cost} {w : ℕ} (hp : smallCost p w) (hq : smallCost q w)
    (h : 2*w+1 ≤ W) : Fits W (combine p q) := by
  simp -implicitDefEqProofs only [combine,bindW,pureW,imulW,imul_out,issueW,Int.natAbs_natCast]
  have h1 := intMul p.num q.den
  have h2 := intMul q.num p.den
  simp only [Int.natAbs_natCast] at h1 h2
  unfold smallCost at hp hq
  exact ⟨⟨by omega,by omega⟩,⟨by omega,by omega⟩,iaddW (by omega),⟨by omega,by omega⟩,trivial⟩

theorem cheaperW {p q : Cost} {w : ℕ} (hp : smallCost p w) (hq : smallCost q w)
    (h : 2*w+1 ≤ W) : Fits W (cheaper p q) := by
  simp -implicitDefEqProofs only [cheaper,bindW,pureW,imulW,imul_out,Int.natAbs_natCast]
  have h1 := intMul p.num q.den
  have h2 := intMul q.num p.den
  simp only [Int.natAbs_natCast] at h1 h2
  unfold smallCost at hp hq
  exact ⟨⟨by omega,by omega⟩,⟨by omega,by omega⟩,iltW (by omega),trivial⟩

def lossWidth (n D : ℕ) := 2*(budget n D+1)+1

theorem baseW (hn : 0 < n) (D : ℕ) :
    3+n.size*2+D.size*2 ≤ budget n D := Nat.le_mul_of_pos_right _ hn

theorem termW (hn : 0 < n) {a b : Tick} (ha : a.1 ≤ D ∧ a.2 ≤ n) (hb : b.1 ≤ D ∧ b.2 ≤ n) :
    Fits (lossWidth n D) (termP n D a b) := by
  have h := baseW hn D
  have := Nat.size_le_size ha.1
  have := Nat.size_le_size ha.2
  have := Nat.size_le_size hb.1
  have := Nat.size_le_size hb.2
  have := Nat.size_le_size (Nat.sub_le b.1 a.1)
  have := Nat.size_le_size (Nat.sub_le b.2 a.2)
  have := sizeSquare (b.2-a.2)
  have := sizeSquare n
  have := sizeSquare D
  have := sizeAdd a.1 b.1
  have := sizeMul 2 (b.2-a.2)
  have := sizeMul (2*(b.2-a.2)) n
  have := sizeMul (2*(b.2-a.2)*n) (b.1-a.1)
  have := sizeMul (2*(b.2-a.2)*n*(b.1-a.1)) (a.1+b.1)
  have := sizeMul (n^2) D
  have := sizeMul ((b.2-a.2)^2) (D^2)
  have : Nat.size 2 = 2 := rfl
  simp -implicitDefEqProofs only [termP,bindW,issueW,issue_out,pow_out,Op.eval,diffW,pureW,lossWidth]
  repeat' first | apply And.intro | trivial | apply (powW _ _ _).1 | omega

theorem lossW (hn : 0 < n) (hd : 0 < D) (l : List Tick) (hl : Valid n D l) :
    Fits (lossWidth n D) (loss n D l) := by
  induction l using loss.induct with
  | case1 a b t ih =>
    have ht : Valid n D (b::t) := ⟨fun _ hx => hl.bound _ (List.mem_cons_of_mem _ hx),hl.chain.tail⟩
    have ha := hl.bound a List.mem_cons_self
    have hb := ht.bound b List.mem_cons_self
    have hab := (List.isChain_cons_cons.mp hl.chain).1.1
    have hp := term_bounded hn hd hab hb.1 hb.2
    have hw : (4*n^2*D^2).size ≤ budget n D+1 := by
      have hh : 4*n^2*D^2 ≤ 8*n^2*D^2 := by gcongr; decide
      rw [← Nat.size_pow]
      exact Nat.size_le_size (hh.trans ((base_bound ..).trans
        (Nat.pow_le_pow_right (by decide) (baseW hn D))))
    simp -implicitDefEqProofs only [loss,bindW,loss_out,ltW]
    have := baseW hn D
    refine ⟨ih ht,⟨(Nat.size_le_size ha.2).trans ?_,(Nat.size_le_size hb.2).trans ?_⟩,?_⟩
    · unfold lossWidth; omega
    · unfold lossWidth; omega
    split
    · simp only [bindW,termP_out]
      exact ⟨termW hn ha hb,combineW (w := budget n D+1)
        ⟨(Nat.size_le_size hp.num).trans hw,(Nat.size_le_size hp.den).trans hw⟩
        (eval_bits hn hd ht) le_rfl⟩
    · exact pureW _
  | case2 l h =>
    rw [loss] <;> try assumption
    exact pureW _

end Width
end LinearZero.GridPath.Meter.Serial.Code
