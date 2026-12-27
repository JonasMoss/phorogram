module

public import LinearZero.RampCodeCountSolve

@[expose] public section
namespace LinearZero.GridPath.Meter.Serial.Code
namespace Count
open Adaptive Scan.Q
variable {α β : Type} {n b k j D : ℕ} {Y : Fin n → ℚ}



theorem stepN (n j : ℕ) : N (stepP n j) ≤ 16+bits n j := by
  simp only [stepP,bindN,issueN,powN,bits]
  omega

theorem shiftN (Y : Fin n → ℚ) (i : Fin n) (s : ℚ) : N (shiftP Y i s) ≤ 13 := by
  simp only [shiftP,bindN,pureN,add_zero]
  exact addN ..

def checkCost (n b : ℕ) :=
  (16+b)+(8+(13+(solveCost n b+(13+(solveCost n b+(9+(1+(1+(b+27)))))))))

theorem checkN (hn : 0 < n) {X : Fin n → ℝ} (hs : spaced (sample X j) (stepQ n j))
    (u : ℚ) (i : Fin n) :
    N (checkP hn (sample X j) j u i) ≤ checkCost n (bits n j) := by
  have hp := solveN hn (bits n j) (query hn hs i (.inr (.inl rfl)))
  have hm := solveN hn (bits n j) (query hn hs i (.inr (.inr rfl)))
  simp -implicitDefEqProofs only [checkP,bindN,stepP_out,div_out,shiftP_out,issueN,powN,probeN,
    checkCost]
  rw [show 1 / (stepDen n j : ℚ) = stepQ n j from rfl]
  grw [stepN,divN,shiftN,hp,shiftN,hm]

theorem centerN (b : ℕ) (w : Fin n → ℕ) : N (centerP b w) ≤ b+n*8 := by
  simp only [centerP,bindN,powN]
  exact Nat.add_le_add le_rfl (tabN _ (fun _ => divN ..))

theorem digits_surjective (b : ℕ) (w : Fin n → ℕ) :
    ∃ X : Fin n → ℝ, digits X b = w := by
  refine ⟨fun i => (w i : ℝ)/2^b,?_⟩
  funext i
  simp [digits]

def roundCost (n b : ℕ) :=
  (b+n*8)+((16+b)+(8+(spaceCost n+(solveCost n b+n*checkCost n b))))

theorem programN (hn : 0 < n) (j : ℕ) (w : Fin n → ℕ) :
    N (program hn j w) ≤ roundCost n (bits n j) := by
  obtain ⟨X,rfl⟩ := digits_surjective (bits n j) w
  simp -implicitDefEqProofs only [program,bindN,stepP_out,div_out,centerP_out,roundCost]
  rw [show 1 / (stepDen n j : ℚ) = stepQ n j from rfl,
    show centre (bits n j) (digits X (bits n j)) = sample X j from rfl]
  refine Nat.add_le_add (centerN ..) (Nat.add_le_add (stepN ..) (Nat.add_le_add (divN ..)
    (Nat.add_le_add (spaceN ..) ?_)))
  unfold branch
  split
  · rename_i h
    have hs := (spaceP_out _ _).mp h
    simp only [every,bindN,pureN,add_zero]
    refine Nat.add_le_add (solveN hn _ (centre_query hn hs)) ?_
    grw [eachN (k := checkCost n (bits n j)) (fun i _ => checkN hn hs _ i),List.length_finRange]
  · exact Nat.zero_le _

set_option maxHeartbeats 2000000 in
theorem polynomial (n b : ℕ) : roundCost n b ≤ roundLimit n*1000*(n+b+2*b+2)^4 := by
  unfold roundCost checkCost solveCost spaceCost arcsCost pathCost rowCost capacity
    orderCost edgeCost keyCost recordCost keysMax recordsMax filterCost legalCost
    proposeCost anchorCost stepCost placeCost cutCost roundLimit limit
  ring_nf
  omega

theorem instruction_bound (hn : 0 < n) (j : ℕ) (w : Fin n → ℕ) :
    (tape (program hn j w)).count ≤ roundLimit n*1000*(span n j)^4 :=
  (programN hn j w).trans (polynomial n (bits n j))

end Count
end LinearZero.GridPath.Meter.Serial.Code
