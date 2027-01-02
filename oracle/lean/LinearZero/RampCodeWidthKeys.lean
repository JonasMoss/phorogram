module

public import LinearZero.RampCodeWidthDecode

@[expose] public section
namespace LinearZero.GridPath.Meter.Serial.Code
namespace Width
open Adaptive Scan.Q
variable {α β : Type} {n b k j D : ℕ} {Y : Fin n → ℚ}


variable {W : ℕ}
variable {L : ℕ} {a z : Mark}

def ListOK (L : ℕ) (l : List ℕ) := ∀ i ∈ l, i.size ≤ L

theorem decodeOK (r : Room Y L W) (k j : ℕ) (R U : ℚ) (hj : j ≤ n) :
    ListOK L (decode Y k j R U) := by
  induction k generalizing j R U with
  | zero => simp [ListOK,decode]
  | succ k ih =>
    have hi : Scan.Q.pick Y j R U ≤ n := (Scan.Q.Bits.chosen_le ⟨j,R,U⟩ Y).trans hj
    intro i h
    rw [decode,List.mem_cons] at h
    rcases h with rfl|h
    · exact (Nat.size_le.mpr Nat.lt_two_pow_self).trans (hi.trans r.count)
    exact ih _ _ _ hi i h

theorem recordOK (r : Room Y L W) {p : Mark × List ℕ} (hp : p ∈ records Y) :
    MarkOK L p.1 ∧ ListOK L p.2 := by
  obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hp
  have ha := (Finset.mem_product.mp hs).1
  exact ⟨endOK r ha,decodeOK r _ _ _ _ (Count.endRank ha)⟩

theorem vertexOK (r : Room Y L W) (ha : a ∈ vertices Y) : MarkOK L a := by
  rcases Finset.mem_insert.mp ha with rfl|h
  · exact originOK (by have := r.many; omega)
  exact endOK r (Finset.mem_filter.mp h).1

theorem keyOK (r : Room Y L W) {e : Key} (he : e ∈ keys Y) : KeyOK L e := by
  rcases Finset.mem_union.mp he with h|h
  · obtain ⟨⟨v,p⟩,hp,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨hv,hp⟩ := Finset.mem_product.mp hp
    have h := recordOK r hp
    exact ⟨vertexOK r hv,h.1,fun i hi => h.2 i (List.mem_reverse.mp (List.mem_of_mem_tail hi))⟩
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp h
  exact ⟨originOK (by have := r.many; omega),vertexOK r hv,by simp⟩

theorem memberW {eq : α → α → P Bool} {x : α} {l : List α}
    (h : ∀ y ∈ l, Fits W (eq x y)) : Fits W (memberP eq x l) := by
  induction l with
  | nil => exact pureW _
  | cons a l ih =>
    simp only [memberP,bindW]
    refine ⟨h _ List.mem_cons_self,?_⟩
    split
    · exact pureW _
    · exact ih fun y hy => h y (List.mem_cons_of_mem _ hy)

theorem dedupW [DecidableEq α] {eq : α → α → P Bool} {l : List α}
    (he : ∀ x y, out (eq x y) = true ↔ x = y)
    (h : ∀ x ∈ l, ∀ y ∈ l, Fits W (eq x y)) : Fits W (dedupP eq l) := by
  induction l with
  | nil => exact pureW _
  | cons x l ih =>
    simp only [dedupP,bindW,pureW,and_true,dedupP_out eq he]
    exact ⟨ih fun a ha b hb => h a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb),
      memberW fun y hy => h x List.mem_cons_self y (List.mem_cons_of_mem _ (List.mem_dedup.mp hy))⟩

theorem listsW {l t : List ℕ} (hl : ListOK L l) (ht : ListOK L t) (hw : L ≤ W) :
    Fits W (sameList l t) ∧ Fits W (lexCounts l t) := by
  induction l generalizing t with
  | nil => cases t <;> exact ⟨pureW _,pureW _⟩
  | cons a l ih =>
    cases t with
    | nil => exact ⟨pureW _,pureW _⟩
    | cons b t =>
      have h := ih (t := t) (fun i hi => hl i (List.mem_cons_of_mem _ hi))
        (fun i hi => ht i (List.mem_cons_of_mem _ hi))
      have hs := (hl a List.mem_cons_self).trans hw
      have hu := (ht b List.mem_cons_self).trans hw
      simp only [sameList,lexCounts,bindW,nnW,ltW,pureW]
      tauto

theorem keyListW (r : ScanRoom Y L W) : Fits W (keyList Y) := by
  have := r.many
  have := r.toRoom.big
  have he : (out (endList Y)).dedup.toFinset = ends Y := by simp
  have ha (x) (h : x ∈ out (endList Y)) := endOK r.toRoom
    (a := x) (by rw [← endList_out,List.mem_toFinset]; exact h)
  simp -implicitDefEqProofs only [keyList,bindW,pureW,and_true,dedupP_out sameMark mark_eq]
  refine ⟨endW r.toRoom,dedupW mark_eq (fun x hx y hy => markW (ha x hx) (ha y hy) (by omega)),
    keepW ?_,recordW r he,dedupW sameRecord_out ?_⟩
  · intro x hx
    exact (ltW ..).mpr ⟨Nat.zero_le _,(ha x (List.mem_dedup.mp hx)).2.trans (by omega)⟩
  intro x hx y hy
  have ok (p) (hp : p ∈ out (recordList Y (out (endList Y)).dedup)) :=
    recordOK (p := p) r.toRoom (by rw [← recordList_out Y he,List.mem_toFinset]; exact hp)
  have h := ok x hx
  have g := ok y hy
  simp only [sameRecord,bindW]
  refine ⟨markW h.1 g.1 (by omega),?_⟩
  split
  · exact (listsW h.2 g.2 (by omega : L ≤ W)).1
  · exact pureW _

end Width
end LinearZero.GridPath.Meter.Serial.Code
