module

public import LinearZero.RampCodeWidthProbe

@[expose] public section
namespace LinearZero.GridPath.Meter.Serial.Code
namespace Width
open Adaptive Scan.Q
variable {α β : Type} {n b k j D : ℕ} {Y : Fin n → ℚ}


variable {W : ℕ}

theorem oneH : H 1 = 1 := rfl
theorem zeroH : H 0 = 1 := rfl
theorem absH (x : ℚ) : H |x| = H x := by
  rcases le_total 0 x with h|h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h,negH]

theorem finSize (i : Fin n) : i.val.size ≤ n :=
  (Nat.size_le_size i.isLt.le).trans (Nat.size_le.mpr Nat.lt_two_pow_self)

theorem spaceW {s : ℚ} {w : ℕ} (hs : H s ≤ w) (hy : ∀ i, H (Y i) ≤ w)
    (h : n+3*w+4 ≤ W) : Fits W (spaceP Y s) := by
  have hz := subH 1 s
  rw [oneH] at hz
  simp -implicitDefEqProofs only [spaceP,every,bindW,pureW,and_true,sub_out]
  refine ⟨subW (by rw [oneH]; omega),eachW ?_⟩
  intro i _
  have := hy i
  simp only [bindW,pureW,and_true]
  refine ⟨lessW (by omega),lessW (by omega),eachW ?_⟩
  intro k _
  have := hy k
  have := finSize i
  have := finSize k
  have := subH (Y i) (Y k)
  simp only [bindW,pureW,and_true,nnW,sub_out]
  exact ⟨subW (by omega),⟨by omega,by omega⟩,lessW (by rw [absH]; omega)⟩

theorem queryH (hy : Query Y (denom n j)) (i : Fin n) : H (Y i) ≤ 2*bits n j+1 :=
  (max_le (hy.num_den i).1 (hy.num_den i).2).trans (denom_size (Nat.zero_lt_of_lt i.isLt) j)

def GraphFits (hn : 0 < n) (j W : ℕ) :=
  ∀ Y : Fin n → ℚ, Query Y (denom n j) →
    Fits W (arcsP hn (bits n j) (scale (bits n j) Y) Y)

theorem solveW (hn : 0 < n) (hy : Query Y (denom n j)) (hg : GraphFits hn j W)
    (hw : 512*(span n j)^2 ≤ W) : Fits W (solveP hn (bits n j) Y) := by
  have := (guardRoom n j).trans hw
  have := denom_size hn j
  simp only [solveP,bindW]
  refine ⟨spaceW (w := 2*bits n j+1) (by rw [zeroH]; omega) (queryH hy) (by omega),?_⟩
  unfold branch
  split
  · simp only [bindW,scaleP_out,arcsP_out]
    exact ⟨(scaleW hy _).mono (by omega),hg Y hy,
      (finish_query hn hy _).mono (by omega)⟩
  · exact pureW _

theorem stepH (n j : ℕ) : H (stepQ n j) ≤ 33+14*n+bits n j := by
  unfold stepQ
  grw [divH,oneH,castH,stepSize]
  omega

theorem shiftW (hy : Query Y (denom n j)) (s : ℚ) (i : Fin n)
    (hs : H s ≤ 33+14*n+bits n j) (hw : 512*(span n j)^2 ≤ W) :
    Fits W (shiftP Y i s) := by
  have := (guardRoom n j).trans hw
  have := queryH hy i
  simp only [shiftP,bindW,pureW,and_true]
  exact addW (by omega)

end Width
end LinearZero.GridPath.Meter.Serial.Code
