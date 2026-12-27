module

public import LinearZero.RampCodeCountScan

@[expose] public section
namespace LinearZero.GridPath.Meter.Serial.Code
namespace Count
open Adaptive Scan.Q
variable {α β : Type} {n b k j D : ℕ} {Y : Fin n → ℚ}



theorem dataN (hn : 0 < n) (e : ↥(edges Y)) : N (jobData hn e) ≤ n*9+n*12 := by
  simp -implicitDefEqProofs only [jobData,mapN,certN,dataP,bindN,pureN,add_zero]
  apply Nat.add_le_add <;> apply tabN <;> intro i <;>
    simp -implicitDefEqProofs only [bindN,issueN] <;> grw [divN]

theorem resolutionN (n b : ℕ) : N (resolution n b) ≤ b+24 := by
  simp only [resolution,bindN,powN]
  grw [mulN,mulN,mulN]
  omega

theorem widthsN (d : Approx.Data n) (b : ℕ) (x : ℚ) :
    N (widthsAt d b x) ≤ b+24+n*46 := by
  simp only [widthsAt,bindN]
  refine Nat.add_le_add (resolutionN ..) (tabN _ ?_)
  intro i
  simp -implicitDefEqProofs only [bindN,rootN]
  grw [mulN,mulN,addN,divN,divN]

theorem midpointN (x y : ℚ) : N (midpoint x y) ≤ 21 := by
  simp only [midpoint,bindN]; grw [addN,divN]

def stepCost (n b : ℕ) := 2*b+59*n+137

theorem bisectN (d : Approx.Data n) (b : ℕ) (L : ℚ) (k : ℕ) (l u : ℚ) :
    N (bisect d b L k l u) ≤ k*stepCost n b+21 := by
  induction k generalizing l u with
  | zero => simpa [bisect] using midpointN l u
  | succ k ih =>
    simp -implicitDefEqProofs only [bisect,bindN,leN,lessN,powN]
    grw [midpointN,widthsN,sumN,resolutionN,subN,mulN,divN,divN,addN,
      branchN (k := k*stepCost n b+21) (Nat.zero_le _)
        (branchN (ih _ _) (branchN (ih _ _) (Nat.zero_le _)))]
    rw [List.length_ofFn,Nat.succ_mul]
    unfold stepCost
    omega

def anchorCost (n b : ℕ) := 16+((b+17+5*n)*stepCost n b+21+(b+24+n*46))

theorem anchorN (d : Approx.Data n) (b : ℕ) (L : ℚ) :
    N (anchored d b L) ≤ anchorCost n b := by
  have hc : Nat.clog 2 n ≤ n := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  simp -implicitDefEqProofs only [anchored,bindN,anchorCost]
  grw [mulN,divN,bisectN,widthsN]
  unfold Approx.Run.steps
  grw [hc]
  omega

theorem lcmN (Y : Fin n → ℚ) (l : List (Fin n)) : N (lcmP Y l) ≤ l.length*4 := by
  induction l with
  | nil => simp [lcmP]
  | cons i l ih =>
    simp only [lcmP,bindN,issueN,List.length_cons,Nat.succ_mul]
    grw [ih,quotientN]

theorem scaleN (b : ℕ) (Y : Fin n → ℚ) : N (scaleP b Y) ≤ 12+5*n+b := by
  simp only [scaleP,bindN,powN,issueN]
  grw [lcmN,Nat.log_le_self]
  rw [List.length_finRange]
  omega

theorem tickN (D : ℕ) (x : ℚ) : N (tickP D x) ≤ 9 := by
  have hf (v : ℚ) : N (floorQ v) = 1 := rfl
  simp only [tickP,bindN,hf]; grw [mulN]

def cutCost (n : ℕ) := n*13+(13+((n+4)*(12*n+48)+(5+(5+9))))

theorem cutN (Y : Fin n → ℚ) (D : ℕ) (e : Key) (w : Fin n → ℚ) (i j : ℕ) :
    N (cutP Y D e (List.ofFn w) i j) ≤ cutCost n := by
  simp -implicitDefEqProofs only [cutP,projectP,bindN,leN,cutCost]
  grw [sumN,subN,boundsN,tickN]
  rw [List.length_drop,List.length_ofFn]
  gcongr
  exact Nat.sub_le _ _


def placeCost (n : ℕ) := n*cutCost n+(cutCost n+9+1)+(2+1+9+9)

theorem placeN (D : ℕ) (Y : Fin n → ℚ) (e : Key) (left : Option ℚ) (w : Fin n → ℚ)
    (he : e.2.2.length ≤ n) : N (placeP D Y e left w) ≤ placeCost n := by
  cases left <;>
    simp -implicitDefEqProofs only [placeP,bindN,pureN,nleN,sameNN,ltN,add_zero,placeCost] <;>
    grw [eachN (k := cutCost n) (by
      intro p _
      simp only [bindN,pureN,add_zero]
      exact cutN ..),List.length_zipIdx,he]
  · grw [cutN,tickN,tickN]
    omega
  · grw [tickN,tickN,tickN]
    omega

theorem firstN (Y : Fin n → ℚ) : N (firstP Y) ≤ n*10 := by
  simp only [firstP,bindN,pureN,add_zero]
  grw [extremaN,List.length_ofFn]

def proposeCost (n b : ℕ) := (n*9+n*12)+(13+(anchorCost n b+(placeCost n+(2+
    (n*10+(5+(5+(5+(13+(anchorCost n b+(placeCost n+(8+(b+24+n*46+(placeCost n+5))))))))))))))

theorem proposeN (hn : 0 < n) (b D : ℕ) (Y : Fin n → ℚ) (e : ↥(edges Y)) :
    N (propose hn b D Y e) ≤ proposeCost n b := by
  have he := key_length (Y := Y) (e := e.val) (Finset.mem_filter.mp e.property).1
  simp -implicitDefEqProofs only [propose,bindN,pureN,ifN,leN,lessN,sameNN,add_zero,proposeCost]
  grw [dataN,subN,anchorN,placeN _ _ _ _ _ he]
  split
  · grw [firstN,branchN (k := 13) (subN ..) (Nat.zero_le _),
      anchorN,placeN _ _ _ _ _ he,mulN,widthsN,placeN _ _ _ _ _ he]
  · omega

end Count
end LinearZero.GridPath.Meter.Serial.Code
