module

public import LinearZero.RampCodeCountScan

@[expose] public section
namespace LinearZero.GridPath.Meter.Serial.Code
namespace Count
open Adaptive Scan.Q
variable {α β : Type} {n b k j D : ℕ} {Y : Fin n → ℚ}



open LossBits

theorem combineN (x y : Cost) : N (combine x y) = 7 := by simp only [combine,bindN,pureN,imulN,iaddN,issueN]
theorem cheaperN (x y : Cost) : N (cheaper x y) = 5 := rfl
theorem termN (n D : ℕ) (x y : Tick) : N (termP n D x y) = 18 := by
  simp -implicitDefEqProofs only [termP,bindN,pureN,issueN,powN,diffN]

theorem lossN (n D : ℕ) (l : List Tick) : N (loss n D l) ≤ l.length*26 := by
  induction l using loss.induct with
  | case1 a b t ih =>
    simp only [loss,bindN,ltN,ifN,pureN,combineN,termN,List.length_cons] at *
    split <;> omega
  | case2 l h =>
    rw [loss] <;> try assumption
    exact Nat.zero_le _

def rowCost (n : ℕ) := 4+((2*n+1)*26+((2*n+1)*26+5))

theorem bestN (n D : ℕ) (v : Tick) (rs : List Row)
    (hr : ∀ r ∈ rs, r.knots.length ≤ 2*n+1) :
    N (best n D v rs) ≤ rs.length*rowCost n := by
  induction rs with
  | nil => simp [best]
  | cons r rs ih =>
    have ht (s : Row) (h : s ∈ rs) := hr s (List.mem_cons_of_mem r h)
    simp -implicitDefEqProofs only [best,bindN,best_out,ifN,pureN,List.length_cons,Nat.succ_mul]
    refine Nat.add_le_add (ih ht) ?_
    have hh (a b : Tick) : N (sameTick a b) = 4 := rfl
    simp only [hh,rowCost]
    split
    · cases hp : pick n D v rs with
      | none => simp
      | some s =>
        simp only [bindN,cheaperN,pureN,add_zero]
        grw [lossN,hr r List.mem_cons_self,lossN,ht s (pick_mem hp).1]
    · omega

def Short (n D : ℕ) (E : List Arc) :=
  ∀ k, ∀ r ∈ table n D E k, r.knots.length ≤ 2*n+1

theorem tableN (n D : ℕ) (E : List Arc) (h : Short n D E) (k : ℕ) (v : Tick) :
    N (best n D v (table n D E k)) ≤ (E.length+1)*rowCost n :=
  (bestN _ _ _ _ (h k)).trans (Nat.mul_le_mul_right _ (GridPath.size ..))

theorem layersN (n D : ℕ) (E : List Arc) (h : Short n D E) (k : ℕ) :
    N (layersP n D E k) ≤ k*(E.length*((E.length+1)*rowCost n)) := by
  induction k with
  | zero => simp [layersP]
  | succ k ih =>
    simp only [layersP,bindN,pureN,add_zero,layersP_out,Nat.succ_mul k]
    refine Nat.add_le_add ih (eachN ?_)
    intro a _
    simp only [bindN,pureN,add_zero]
    exact tableN _ _ _ h _ _

theorem countsN (l : List ℕ) : N (countsP l) ≤ l.length*2 := by
  induction l using countsP.induct with
  | case1 i j t ih =>
    simp only [countsP,bindN,ltN,ifN,pureN,issueN,List.length_cons] at *
    split <;> omega
  | case2 l h =>
    rw [countsP] <;> try assumption
    exact Nat.zero_le _

def pathCost (n m : ℕ) := n*(m*((m+1)*rowCost n))+
    ((m+1)*rowCost n+((2*n+1)*26+(6+(2*n+1)*2)))

theorem finishN (n D : ℕ) (E : List Arc) (h : Short n D E) {m : ℕ} (hm : E.length ≤ m) :
    N (finishP n D E) ≤ pathCost n m := by
  simp -implicitDefEqProofs only [finishP,bindN,layersP_out,best_out,pathCost]
  refine Nat.add_le_add ((layersN _ _ _ h _).trans (by gcongr))
    (Nat.add_le_add ((tableN _ _ _ h _ _).trans (by gcongr)) ?_)
  cases hp : pick n D (D,n) (table n D E n) with
  | none => exact Nat.zero_le _
  | some r =>
    have hr := h n r (pick_mem hp).1
    simp only [bindN,pureN,add_zero]
    grw [lossN,hr,normN,countsN,List.length_map,hr]

theorem probeN (G T : ℕ) (c p m : Cost) : N (probeP G T c p m) = 27 := by
  simp -implicitDefEqProofs only [probeP,bindN,pureN,imulN,combineN,cheaperN]

end Count
end LinearZero.GridPath.Meter.Serial.Code
