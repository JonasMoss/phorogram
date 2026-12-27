module

public import LinearZero.RampCodeWidthBisect

@[expose] public section
namespace LinearZero.GridPath.Meter.Serial.Code
namespace Width
open Adaptive Scan.Q
variable {α β : Type} {n b k j D : ℕ} {Y : Fin n → ℚ}


variable {W : ℕ}
variable {L : ℕ} {a z : Mark}

theorem legalW (r : Room Y L W) (hd : D.size ≤ 5*L) {p : Arc}
    (hp : Stored n D p) : Fits W (legalP Y D p) := by
  have := r.big
  have := r.many
  have := r.count
  have hs (t) (ht : t ∈ p.knots) : t.1.size ≤ 5*L ∧ t.2.size ≤ L :=
    ⟨(Nat.size_le_size (hp.2 t ht).1).trans hd, (Nat.size_le_size (hp.2 t ht).2).trans
      ((Nat.size_le.mpr Nat.lt_two_pow_self).trans r.count)⟩
  have hm : p.mid.length ≤ n := by
    have h := hp.1
    simp [Arc.knots] at h
    omega
  have := (Nat.size_le.mpr Nat.lt_two_pow_self).trans hm
  have := (hs p.src (by simp [Arc.knots])).2
  have hdst := (hs p.dst (by simp [Arc.knots])).2
  have := Nat.size_le_size (Nat.sub_le p.dst.2 p.src.2)
  have := sizeAdd p.mid.length 1
  have := sizeMul 2 (p.dst.2-p.src.2)
  have : Nat.size 2 = 2 := rfl
  have := Nat.size_one
  simp -implicitDefEqProofs only [legalP,every,bindW,ltW,nleW,issueW,issue_out,Op.eval,lengthP_out,
    pureW,and_true]
  refine ⟨⟨by omega,by omega⟩,lengthW (by omega) (by omega),⟨by omega,by omega⟩,
    ⟨by omega,by omega⟩,⟨by omega,by omega⟩,⟨by omega,by omega⟩,chainW ?_,eachW ?_⟩
  · intro x hx y hy
    have := hs x hx
    have := hs y hy
    simp only [bindW,ltW,nleW,pureW,and_true]
    omega
  intro x hx
  have := hs x hx
  have := castH x.1
  have := castH D
  have : n.size ≤ n := Nat.size_le.mpr Nat.lt_two_pow_self
  simp only [bindW,nleW,div_out,pureW,and_true]
  exact ⟨divW (by omega),⟨by omega,by omega⟩,⟨by omega,by omega⟩,
    insideW r ((divH ..).trans (by omega)) (by omega)⟩

end Width
end LinearZero.GridPath.Meter.Serial.Code
