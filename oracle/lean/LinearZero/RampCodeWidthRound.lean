module

public import LinearZero.RampCodeWidthSolve

@[expose] public section
namespace LinearZero.GridPath.Meter.Serial.Code
namespace Width
open Adaptive Scan.Q
variable {α β : Type} {n b k j D : ℕ} {Y : Fin n → ℚ}


variable {W : ℕ}

open LossBits

theorem checkW (hn : 0 < n) {X : Fin n → ℝ} (hs : spaced (sample X j) (stepQ n j))
    (hg : GraphFits hn j W) (hw : 512*(span n j)^2 ≤ W) (i : Fin n) :
    Fits W (checkP hn (sample X j) j (out (solveP hn (bits n j) (sample X j))).1 i) := by
  have hc := centre_query hn hs
  have hp := query hn hs i (.inr (.inl rfl))
  have hm := query hn hs i (.inr (.inr rfl))
  have := (guardRoom n j).trans hw
  have := stepSize n j
  have := castH (stepDen n j)
  have := (powW n 9 le_rfl).2
  have := sizeMul 160000 (n^9)
  have : n.size ≤ n := Nat.size_le.mpr Nat.lt_two_pow_self
  have : Nat.size 160000 = 18 := by decide
  have h2 : Nat.size 2 = 2 := rfl
  have hg' := Nat.size_le_size (gapDen_le hn j)
  rw [Nat.size_pow] at hg'
  simp -implicitDefEqProofs only [checkP,bindW,stepP_out,div_out,shiftP_out,issueW,issue_out,
    Op.eval,pow_out]
  rw [show 1 / (stepDen n j : ℚ) = stepQ n j from rfl]
  refine ⟨(stepW n j).mono hw,divW (by rw [oneH]; omega),shiftW hc _ i (stepH ..) hw,
    solveW hn hp hg hw,shiftW hc _ i (by rw [negH]; exact stepH ..) hw,solveW hn hm hg hw,
    (powW _ _ (by omega)).1,⟨by omega,by omega⟩,⟨by omega,by omega⟩,
    (powW _ _ (by rw [h2]; omega)).1,?_⟩
  exact (probeW (G := gapDen n j) (resultW hn hc) (resultW hn hp) (resultW hn hm)
    (by unfold probeSize; omega) (by rw [Nat.size_pow]; unfold probeSize; omega)
    (by unfold probeSize; omega)).mono ((probeSize_le ..).trans hw)

theorem centerW (w : Fin n → ℕ) (hw : ∀ i, w i < 2^bits n j)
    (h : 512*(span n j)^2 ≤ W) : Fits W (centerP (bits n j) w) := by
  have := (guardRoom n j).trans h
  have h2 : Nat.size 2 = 2 := rfl
  simp only [centerP,bindW,pow_out]
  refine ⟨(powW _ _ (by rw [h2]; omega)).1,tabW ?_⟩
  intro i
  apply divW
  grw [castH,castH,Nat.size_pow,Nat.size_le.mpr (hw i)]
  omega

theorem centerH (w : Fin n → ℕ) (hw : ∀ i, w i < 2^bits n j) (i : Fin n) :
    H (centre (bits n j) w i) ≤ 33+14*n+2*bits n j := by
  unfold centre
  rw [show (2:ℚ)^bits n j = ((2^bits n j:ℕ):ℚ) by norm_cast]
  grw [divH,castH,castH,Nat.size_pow,Nat.size_le.mpr (hw i)]
  omega

theorem programW (hn : 0 < n) (w : Fin n → ℕ) (hw : ∀ i, w i < 2^bits n j)
    (hg : GraphFits hn j W) (h : 512*(span n j)^2 ≤ W) : Fits W (program hn j w) := by
  obtain ⟨X,rfl⟩ := Count.digits_surjective (bits n j) w
  have := (guardRoom n j).trans h
  have := stepSize n j
  have := castH (stepDen n j)
  simp -implicitDefEqProofs only [program,bindW,centerP_out,stepP_out,div_out]
  rw [show 1 / (stepDen n j : ℚ) = stepQ n j from rfl,
    show centre (bits n j) (digits X (bits n j)) = sample X j from rfl]
  refine ⟨centerW _ hw h,(stepW ..).mono h,divW (by rw [oneH]; omega),
    spaceW (w := 33+14*n+2*bits n j) ((stepH ..).trans (by omega)) (centerH _ hw)
      (by omega),?_⟩
  unfold branch
  split
  · rename_i ok
    have hs := (spaceP_out _ _).mp ok
    simp only [every,bindW,pureW,and_true]
    exact ⟨solveW hn (centre_query hn hs) hg h,eachW fun i _ => checkW hn hs hg h i⟩
  · exact pureW _

end Width
end LinearZero.GridPath.Meter.Serial.Code
