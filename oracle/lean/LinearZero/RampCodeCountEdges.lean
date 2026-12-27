module

public import LinearZero.RampCodeCountKeys

@[expose] public section
namespace LinearZero.GridPath.Meter.Serial.Code
namespace Count
open Adaptive Scan.Q
variable {α β : Type} {n b k j D : ℕ} {Y : Fin n → ℚ}



theorem memN (a : Mark) (vs : List Mark) : N (memMark a vs) ≤ vs.length*12 := by
  simp only [memMark,someAt,bindN,pureN,add_zero]
  exact eachN (by intros; rfl)

def filterCost (n : ℕ) := 1+((n+2)*(12*n^2+108*n+260)+((2*n+2)*12+(2*n+2)*12))
def edgeCost (n : ℕ) := keyCost n+(keysMax n^2*(12+(12+n*2))+keysMax n*filterCost n)

theorem edgeN (Y : Fin n → ℚ) : N (edgeKeys Y) ≤ edgeCost n := by
  obtain ⟨hv,hk⟩ := keySizes Y
  have hl (e : Key) (h : e ∈ (out (keyList Y)).2) : e.2.2.length ≤ n :=
    key_length (Y := Y) (e := e) (by rw [← (keyList_out Y).2,List.mem_toFinset]; exact h)
  simp -implicitDefEqProofs only [edgeKeys,bindN,dedupP_out sameKey sameKey_out]
  refine Nat.add_le_add (keyN _) (Nat.add_le_add ?_ ?_)
  · grw [dedupN sameKey_out (k := 12+(12+n*2)) (by
      intro x hx y
      simp only [sameKey,bindN,pureN,sameMarkN,add_zero]
      grw [sameListN,hl x hx]),hk]
  · refine (keepN (k := filterCost n) ?_).trans
      (Nat.mul_le_mul_right _ ((List.dedup_sublist _).length_le.trans hk))
    intro x hx
    simp -implicitDefEqProofs only [bindN,pureN,ltN,add_zero,filterCost]
    grw [validN,hl x (List.mem_dedup.mp hx),memN,memN,hv]

theorem lexN (l r : List ℕ) : N (lexCounts l r) ≤ l.length*3 := by
  induction l generalizing r with
  | nil => simp [lexCounts]
  | cons x l ih =>
    cases r with
    | nil => simp [lexCounts]
    | cons y r =>
      simp only [lexCounts,bindN,pureN,ltN,sameNN,List.length_cons]
      have := ih r
      omega

theorem compareN (x y : Edge Y) : N (keyLE x.val y.val) ≤ n*3+36 := by
  have hx := key_length (Y := Y) (e := x.val) (Finset.mem_filter.mp x.property).1
  simp -implicitDefEqProofs only [keyLE,bindN,pureN,lessN,ltN,sameQN,sameNN]
  grw [lexN,hx]
  omega

theorem insertN (x : Edge Y) (l : List (Edge Y)) : N (insertP x l) ≤ l.length*(n*3+36) := by
  induction l with
  | nil => simp [insertP]
  | cons y l ih =>
    simp only [insertP,bindN,ifN,pureN,add_zero,List.length_cons,Nat.succ_mul]
    rw [add_comm (l.length*_)]
    exact Nat.add_le_add (compareN ..) (by split <;> first | assumption | exact Nat.zero_le _)

theorem sortN (l : List (Edge Y)) : N (sortP l) ≤ l.length^2*(n*3+36) := by
  induction l with
  | nil => simp [sortP]
  | cons x l ih =>
    simp only [sortP,bindN,sortP_out,List.length_cons]
    grw [ih,insertN,(List.perm_insertionSort _ _).length_eq]
    ring_nf
    omega

def orderCost (n : ℕ) := edgeCost n+keysMax n^2*(n*3+36)

theorem orderN (Y : Fin n → ℚ) : N (ordered Y) ≤ orderCost n := by
  have hl : (out (edgeKeys Y)).length ≤ keysMax n := by
    rw [← List.toFinset_card_of_nodup (edgeKeys_nodup Y),edgeKeys_out]
    exact edge_count Y
  simp -implicitDefEqProofs only [ordered,bindN,certN,out_certify,orderCost]
  grw [edgeN,sortN]
  simp only [typed,List.length_map,List.length_attach]
  grw [hl]

end Count
end LinearZero.GridPath.Meter.Serial.Code
