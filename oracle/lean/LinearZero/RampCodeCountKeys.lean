module

public import LinearZero.RampCodeCountScan

@[expose] public section
namespace LinearZero.GridPath.Meter.Serial.Code
namespace Count
open Adaptive Scan.Q
variable {α β : Type} {n b k j D : ℕ} {Y : Fin n → ℚ}



theorem memberN {eq : α → α → P Bool} {x : α} {l : List α}
    (h : ∀ y ∈ l, N (eq x y) ≤ k) : N (memberP eq x l) ≤ l.length*k := by
  induction l with
  | nil => simp [memberP]
  | cons y l ih =>
    simp only [memberP,bindN,ifN,pureN,List.length_cons,Nat.succ_mul]
    rw [add_comm _ k]
    refine Nat.add_le_add (h _ List.mem_cons_self) ?_
    split
    · exact Nat.zero_le _
    · exact ih fun _ hy => h _ (List.mem_cons_of_mem _ hy)

theorem dedupN [DecidableEq α] {eq : α → α → P Bool} {l : List α}
    (he : ∀ x y, out (eq x y) = true ↔ x = y)
    (h : ∀ x ∈ l, ∀ y, N (eq x y) ≤ k) : N (dedupP eq l) ≤ l.length^2*k := by
  induction l with
  | nil => simp [dedupP]
  | cons x l ih =>
    simp only [dedupP,bindN,pureN,add_zero,dedupP_out eq he,List.length_cons]
    refine (Nat.add_le_add (ih (fun a ha => h _ (List.mem_cons_of_mem _ ha)))
      (memberN (k := k) fun y _ => h _ List.mem_cons_self y)).trans ?_
    grw [(List.dedup_sublist l).length_le]
    ring_nf
    omega

theorem sameListN (l r : List ℕ) : N (sameList l r) ≤ l.length*2 := by
  induction l generalizing r with
  | nil => cases r <;> simp [sameList]
  | cons x l ih =>
    cases r with
    | nil => simp [sameList]
    | cons y r =>
      simp only [sameList,bindN,pureN,sameNN,List.length_cons]
      have := ih r
      omega

def recordsMax (n : ℕ) := (2*n+1)*((864*n^2+1)*(n+1))
def keysMax (n : ℕ) := (2*n+2)*recordsMax n + (2*n+2)

theorem endSize (Y : Fin n → ℚ) : (out (endList Y)).length = 2*n+1 := by
  simp -implicitDefEqProofs [endList,two_mul]

theorem endN (Y : Fin n → ℚ) : N (endList Y) ≤ n*(6*n)+n*(6*n) := by
  simp only [endList,bindN,pureN,add_zero]
  grw [eachN (k := 6*n) (by intro i _; simp only [bindN,pureN,add_zero]; exact rankN _ _ lessN),
    eachN (k := 6*n) (by intro i _; simp only [bindN,pureN,add_zero]; exact rankN _ _ leN)]
  simp

theorem endRank {x : Mark} (h : x ∈ ends Y) : x.2 ≤ n := by
  rcases Finset.mem_insert.mp h with rfl|h
  · exact le_rfl
  rcases Finset.mem_union.mp h with h|h <;>
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h <;>
    simp only [below,upto] <;> apply le_trans (Finset.card_le_univ _) <;> simp

theorem productSize (l : List α) (r : List β) : (l.product r).length = l.length*r.length :=
  List.length_product l r

theorem recordSize (Y : Fin n → ℚ) {es : List Mark} (hs : es.length ≤ 2*n+1) :
    (out (recordList Y es)).length ≤ recordsMax n := by
  simp -implicitDefEqProofs [recordList,recordsMax,productSize,Op.eval]
  exact hs

theorem recordDepth {x : Mark × List ℕ} (h : x ∈ records Y) : x.2.length ≤ n := by
  obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp h
  rw [decode_length]
  exact Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_product.mp hs).2).2)

def recordCost (n : ℕ) := 36+recordsMax n*(8+n*(n*(207+(n+1)*(12*n+33))+184))

theorem recordN (Y : Fin n → ℚ) {es : List Mark} (hs : es.length ≤ 2*n+1)
    (he : es.toFinset = ends Y) : N (recordList Y es) ≤ recordCost n := by
  simp -implicitDefEqProofs only [recordList,bindN,issueN,issue_out,powN,pow_out,Op.eval]
  grw [meshN,divN,eachN (k := 8+n*(n*(207+(n+1)*(12*n+33))+184)) (by
    intro e h
    obtain ⟨ha,hb⟩ := List.mem_product.mp h
    have hj := endRank (Y := Y) (by rw [← he,List.mem_toFinset]; exact ha : e.1 ∈ ends Y)
    have hk := Nat.le_of_lt_succ (List.mem_range.mp (List.mem_product.mp hb).2)
    simp only [bindN,pureN,add_zero]
    grw [mulN,decodeN _ _ _ _ _ hj,hk])]
  simp only [productSize,List.length_range,recordCost,recordsMax]
  grw [hs]
  ring_nf
  exact le_rfl

theorem keySizes (Y : Fin n → ℚ) :
    (out (keyList Y)).1.length ≤ 2*n+2 ∧ (out (keyList Y)).2.length ≤ keysMax n := by
  have hs := (List.dedup_sublist (l := out (endList Y))).length_le.trans_eq (endSize Y)
  have hv := Nat.succ_le_succ ((List.length_filter_le (fun a : Mark => out (lt 0 a.2))
    (out (endList Y)).dedup).trans hs)
  have hr := (List.dedup_sublist (l := out (recordList Y (out (endList Y)).dedup))).length_le.trans
    (recordSize Y hs)
  simp -implicitDefEqProofs only [keyList,out_bind,out_pure,keep_out,dedupP_out sameMark mark_eq,
    dedupP_out sameRecord sameRecord_out,List.length_append,List.length_map,productSize,
    List.length_cons]
  exact ⟨hv,Nat.add_le_add (Nat.mul_le_mul hv hr) hv⟩

def keyCost (n : ℕ) := n*(6*n)+n*(6*n) + ((2*n+1)^2*12 +
    ((2*n+1)*1 + (recordCost n + recordsMax n^2*(12+n*2))))

theorem keyN (Y : Fin n → ℚ) : N (keyList Y) ≤ keyCost n := by
  have hs := (List.dedup_sublist (l := out (endList Y))).length_le.trans_eq (endSize Y)
  have he : (out (endList Y)).dedup.toFinset = ends Y := by simp
  simp -implicitDefEqProofs only [keyList,bindN,pureN,add_zero,dedupP_out sameMark mark_eq]
  unfold keyCost
  refine Nat.add_le_add (endN _) (Nat.add_le_add ?_ (Nat.add_le_add ?_ (Nat.add_le_add
    (recordN Y hs he) ?_)))
  · grw [dedupN mark_eq (k := 12) (by intros; rfl),endSize]
  · grw [keepN (k := 1) (by intros; rfl),hs]
  · grw [dedupN sameRecord_out (k := 12+n*2) (by
      intro x hx y
      have hd := recordDepth (Y := Y) (x := x) (by
        rw [← recordList_out Y he,List.mem_toFinset]; exact hx)
      simp only [sameRecord,bindN,ifN,pureN,sameMarkN]
      split
      · grw [sameListN,hd]
      · omega),recordSize Y hs]

end Count
end LinearZero.GridPath.Meter.Serial.Code
