module

public import LinearZero.RampCodeCountPath
public import LinearZero.RampCodeCountSearch
public import LinearZero.RampCodeCountEdges

@[expose] public section
namespace LinearZero.GridPath.Meter.Serial.Code
namespace Count
open Adaptive Scan.Q
variable {α β : Type} {n b k j D : ℕ} {Y : Fin n → ℚ}



def legalCost (n : ℕ) := 1+((n+2)+(1+(1+(1+(1+((n+2)*2+(n+2)*(12*n+12)))))))

theorem legalN (Y : Fin n → ℚ) (D : ℕ) (a : Arc) (ha : a.knots.length ≤ n+2) :
    N (legalP Y D a) ≤ legalCost n := by
  have hm : a.mid.length ≤ n+2 := by simp [Arc.knots] at ha; omega
  simp -implicitDefEqProofs only [legalP,every,bindN,pureN,ltN,nleN,lengthN,issueN,add_zero,legalCost]
  grw [hm,chainN (k := 2) (by intros; rfl),eachN (k := 12*n+12) (by
    intro t _
    simp only [bindN,pureN,nleN]
    grw [divN,insideN]
    omega),ha]

def spaceCost (n : ℕ) := 13+n*(5+(5+n*20))

theorem spaceN (Y : Fin n → ℚ) (s : ℚ) : N (spaceP Y s) ≤ spaceCost n := by
  simp -implicitDefEqProofs only [spaceP,every,bindN,pureN,add_zero,spaceCost]
  grw [subN,eachN (k := 5+(5+n*20)) (by
    intro i _
    simp only [bindN,lessN,pureN,add_zero]
    grw [eachN (k := 20) (by
      intro i _
      simp only [bindN,pureN,sameNN,lessN]
      grw [subN]),List.length_finRange]),List.length_finRange]

def capacity (n : ℕ) := 11000*(n+1)^5
def arcsCost (n b : ℕ) := orderCost n+(capacity n*proposeCost n b+capacity n*legalCost n)

theorem arcsN (hn : 0 < n) (b : ℕ) (hy : Query Y D) :
    N (arcsP hn b (scale b Y) Y) ≤ arcsCost n b := by
  obtain ⟨_,_,_,_,he,hg,_⟩ := sizes hn hy b (le_refl (n+1))
  have hm : (generate hn b Y).length ≤ capacity n := (Nat.le_succ _).trans hg
  have hl : (edgeList Y).length ≤ capacity n := by
    rw [edgeList_length]; exact (Nat.le_succ _).trans he
  simp -implicitDefEqProofs only [arcsP,bindN,ordered_out,each_out,propose_out]
  refine Nat.add_le_add (orderN _) (Nat.add_le_add
    ((eachN (fun _ _ => proposeN ..)).trans (Nat.mul_le_mul_right _ hl)) ?_)
  rw [← List.flatMap_def]
  exact (keepN (l := generate hn b Y) (fun a ha => legalN _ _ _ (raw_stored hn hy ha).1)).trans
    (Nat.mul_le_mul_right _ hm)

def solveCost (n b : ℕ) := spaceCost n+(12+5*n+b+(arcsCost n b+pathCost n (capacity n)))

theorem solveN (hn : 0 < n) (b : ℕ) (hy : Query Y D) :
    N (solveP hn b Y) ≤ solveCost n b := by
  have hsp : spaced Y 0 := by
    intro i
    refine ⟨(hy.inside i).1,by simpa using (hy.inside i).2,?_⟩
    intro k hk
    exact abs_pos.mpr (sub_ne_zero.mpr (fun eq => hk (hy.inj eq.symm)))
  have h : Short n (scale b Y) (arcs (generate hn) b Y) :=
    fun k _ hr => (path_word hn hsp (generate hn) b k hr hr).1
  obtain ⟨_,_,_,_,_,_,ha⟩ := sizes hn hy b (le_refl (n+1))
  rw [prepare_eq] at ha
  simp only [solveP,bindN,solveCost]
  refine Nat.add_le_add (spaceN ..) (branchN ?_ (Nat.zero_le _))
  simp only [bindN,scaleP_out,arcsP_out]
  exact Nat.add_le_add (scaleN ..) (Nat.add_le_add (arcsN hn b hy)
    (finishN _ _ _ h ((Nat.le_succ _).trans ha)))

end Count
end LinearZero.GridPath.Meter.Serial.Code
