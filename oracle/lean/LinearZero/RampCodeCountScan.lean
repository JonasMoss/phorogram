module

public import LinearZero.RampCodeCount

@[expose] public section
namespace LinearZero.GridPath.Meter.Serial.Code
namespace Count
open Adaptive Scan.Q
variable {α β : Type} {n b k j D : ℕ} {Y : Fin n → ℚ}



theorem lengthN (l : List α) : N (lengthP l) = l.length := by
  induction l <;> simp [lengthP, *]

theorem sumN (l : List ℚ) : N (sumQ l) ≤ l.length*13 := by
  induction l with
  | nil => simp [sumQ]
  | cons a l ih =>
    simp only [sumQ,bindN,List.length_cons,add_mul,one_mul]
    exact Nat.add_le_add ih (addN ..)

theorem sameNN (x y : ℕ) : N (sameN x y) = 2 := rfl
theorem sameQN (x y : ℚ) : N (sameQ x y) = 10 := rfl
theorem sameMarkN (x y : Mark) : N (sameMark x y) = 12 := rfl
theorem nleN (x y : ℕ) : N (nle x y) = 1 := rfl

theorem rankN (Y : Fin n → ℚ) (q : ℚ) {cmp : ℚ → ℚ → P Bool}
    (h : ∀ x y, N (cmp x y) = 5) : N (rank Y q cmp) ≤ 6*n := by
  simp only [rank,bindN,lengthN,keep_out]
  refine (Nat.add_le_add (eachKeep Y q cmp h) (List.length_filter_le ..)).trans ?_
  simp only [List.length_finRange]; omega
where
  eachKeep (X : Fin n → ℚ) (v : ℚ) (f : ℚ → ℚ → P Bool) (hf : ∀ x y, N (f x y) = 5) :
      N (keep (fun i => f (X i) v) (List.finRange n)) ≤ (List.finRange n).length*5 :=
    keepN fun _ _ => (hf ..).le

theorem insideN (Y : Fin n → ℚ) (q : ℚ) (i : ℕ) : N (inside Y q i) ≤ 12*n+2 := by
  simp only [inside,bindN,pureN,nleN]
  have := rankN Y q lessN
  have := rankN Y q leN
  omega

theorem extremaN (l : List ℚ) : N (extrema l) ≤ l.length*10 := by
  induction l using extrema.induct <;>
    simp only [extrema,bindN,pureN,leN,List.length_cons,List.length_nil] at * <;> omega

theorem boundsN (Y : Fin n → ℚ) (a z : Mark) (k : ℕ) :
    N (boundsP Y a z k) ≤ (n+4)*(12*n+48) := by
  simp -implicitDefEqProofs only [boundsP,bindN,keep_out]
  refine (Nat.add_le_add (keepN (k := 12*n+38) ?_)
    ((extremaN _).trans (Nat.mul_le_mul_right 10 (List.length_filter_le ..)))).trans ?_
  · intro x _
    simp only [bindN,leN,sameNN,sameQN,pureN]
    have := insideN Y x k
    omega
  · simp only [List.length_cons,List.length_ofFn]; ring_nf; exact le_rfl

theorem midN (Y : Fin n → ℚ) (a z : Mark) (k : ℕ) :
    N (midP Y a z k) ≤ (n+4)*(12*n+48)+34 := by
  simp -implicitDefEqProofs only [midP,bindN,pureN]
  grw [boundsN,subN,mulN,addN]

theorem validN (Y : Fin n → ℚ) (a z : Mark) (cs : List ℕ) :
    N (validP Y a z cs) ≤ (cs.length+2)*(12*n^2+108*n+260) := by
  simp -implicitDefEqProofs only [validP,every,bindN,pureN,sameMarkN,sameNN,add_zero]
  grw [midN,eachN (k := (n+4)*(12*n+48)+34) (fun i _ => midN Y a z i),
    chainN (k := 1) (by intros; rfl),chainN (k := 6) (by intros; rfl),
    eachN (k := 12*n+12) (by
      intro p _
      simp only [bindN,pureN,leN]
      have := insideN Y p.1 p.2
      omega)]
  simp only [each_out,List.length_cons,List.length_append,List.length_map,List.length_nil]
  ring_nf
  omega

theorem meshN (n : ℕ) : N (meshP n) ≤ 24 := by
  simp only [meshP,bindN]; grw [divN,mulN,divN]
theorem shareN (n i j : ℕ) : N (shareP n i j) ≤ 29 := by
  simp only [shareP,bindN]; grw [divN,divN,subN]
theorem rootN (v : ℚ) : N (rootQ v) = 1 := rfl
theorem bodyN (t u q : ℚ) : N (widthBody t u q) ≤ 54 := by
  simp -implicitDefEqProofs only [widthBody,bindN,rootN]
  grw [divN,mulN,subN,mulN,divN,mulN]
theorem widthN (n : ℕ) (u q : ℚ) : N (widthP n u q) ≤ 120 := by
  simp -implicitDefEqProofs only [widthP,bindN,ifN,leN,pureN]
  grw [meshN,mulN,divN,mulN]
  split
  · grw [bodyN]; decide
  · decide

theorem trialN (Y : Fin n → ℚ) (j : ℕ) (R U : ℚ) (i : ℕ) :
    N (trial Y j R U i) ≤ 207+(n+1)*(12*n+33) := by
  simp -implicitDefEqProofs only [trial,someAt,bindN,pureN,add_zero]
  grw [shareN,widthN,subN,mulN,subN,meshN,eachN (k := 12*n+33) (by
    intro z _
    simp -implicitDefEqProofs only [bindN,pureN,leN]
    grw [insideN,subN,mulN])]
  simp only [List.length_cons,List.length_ofFn]
  omega


theorem seekN (Y : Fin n → ℚ) (j : ℕ) (R U : ℚ) (k : ℕ) :
    N (seek Y j R U k) ≤ k*(207+(n+1)*(12*n+33)) := by
  induction k with
  | zero => simp [seek]
  | succ k ih =>
    simp only [seek,bindN,ifN,pureN]
    rw [Nat.succ_mul,add_comm (k*_)]
    exact Nat.add_le_add (trialN ..) (by split <;> first | assumption | exact Nat.zero_le _)

theorem decodeN (Y : Fin n → ℚ) (k j : ℕ) (R U : ℚ) (hj : j ≤ n) :
    N (decodeP Y k j R U) ≤ k*(n*(207+(n+1)*(12*n+33))+184) := by
  induction k generalizing j R U with
  | zero => simp [decodeP]
  | succ k ih =>
    simp -implicitDefEqProofs only [decodeP,bindN,pureN,add_zero,issueN,issue_out,Op.eval]
    have hi : out (seek Y j R U (j-1)) ≤ n := by
      rw [seek_out]
      exact (Nat.findGreatest_le _).trans (by omega)
    grw [seekN,Nat.mul_le_mul_right (207+(n+1)*(12*n+33)) (show j-1 ≤ n by omega),
      shareN,widthN,subN,mulN,subN,ih _ _ _ hi]
    rw [Nat.succ_mul k]
    omega

end Count
end LinearZero.GridPath.Meter.Serial.Code
