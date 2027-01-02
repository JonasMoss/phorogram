module

public import LinearZero.RampCodeWidthKeys

@[expose] public section
namespace LinearZero.GridPath.Meter.Serial.Code
namespace Width
open Adaptive Scan.Q
variable {α β : Type} {n b k j D : ℕ} {Y : Fin n → ℚ}


variable {W : ℕ}
variable {L : ℕ} {a z : Mark}

theorem sameKeyW {e f : Key} (he : KeyOK L e) (hf : KeyOK L f) (hw : 2*L+1 ≤ W) :
    Fits W (sameKey e f) := by
  simp only [sameKey,bindW,pureW,and_true]
  exact ⟨markW he.1 hf.1 hw,markW he.2.1 hf.2.1 hw,
    (listsW he.2.2 hf.2.2 (by omega : L ≤ W)).1⟩

theorem edgeW (r : ScanRoom Y L W) : Fits W (edgeKeys Y) := by
  have := r.toRoom.big
  have := r.many
  have ok (x) (h : x ∈ (out (keyList Y)).2) := keyOK r.toRoom (e := x)
    (by rw [← (keyList_out Y).2,List.mem_toFinset]; exact h)
  have mem (p : Mark) (hp : MarkOK L p) : Fits W (memMark p (out (keyList Y)).1) := by
    simp only [memMark,someAt,bindW,pureW,and_true]
    exact eachW fun x hx => markW hp (vertexOK r.toRoom
      (by rw [← (keyList_out Y).1,List.mem_toFinset]; exact hx)) (by omega)
  simp -implicitDefEqProofs only [edgeKeys,bindW,dedupP_out sameKey sameKey_out]
  refine ⟨keyListW r,dedupW sameKey_out (fun x hx y hy =>
    sameKeyW (ok x hx) (ok y hy) (by omega)),keepW ?_⟩
  intro e he
  have h := ok e (List.mem_dedup.mp he)
  simp only [bindW,pureW,ltW]
  exact ⟨⟨h.1.2.trans (by omega),h.2.1.2.trans (by omega)⟩,validW r.toRoom h,
    mem _ h.1,mem _ h.2.1,trivial⟩

theorem edgeOK (r : Room Y L W) (x : Edge Y) : KeyOK L x.val :=
  keyOK r (Finset.mem_filter.mp x.property).1

theorem keyLEW (r : Room Y L W) (x y : Edge Y) : Fits W (keyLE x.val y.val) := by
  have := r.big
  have := r.many
  obtain ⟨⟨ha,hb⟩,⟨hc,hd⟩,hl⟩ := edgeOK r x
  obtain ⟨⟨he,hf⟩,⟨hg,hh⟩,ht⟩ := edgeOK r y
  simp -implicitDefEqProofs only [keyLE,bindW,pureW,ltW,nnW]
  exact ⟨lessW (by omega),⟨by omega,by omega⟩,lessW (by omega),⟨by omega,by omega⟩,
    (listsW hl ht (by omega : L ≤ W)).2,sameW (by omega),⟨by omega,by omega⟩,
    sameW (by omega),⟨by omega,by omega⟩,trivial⟩

theorem insertW (r : Room Y L W) (x : Edge Y) (l : List (Edge Y)) : Fits W (insertP x l) := by
  induction l with
  | nil => exact pureW _
  | cons y l ih =>
    simp only [insertP,bindW]
    refine ⟨keyLEW r x y,?_⟩
    split
    · exact pureW _
    · exact bindW.mpr ⟨ih,pureW _⟩

theorem sortW (r : Room Y L W) (l : List (Edge Y)) : Fits W (sortP l) := by
  induction l with
  | nil => exact pureW _
  | cons x l ih => exact bindW.mpr ⟨ih,insertW r _ _⟩

theorem orderedW (r : ScanRoom Y L W) : Fits W (ordered Y) := by
  simp only [ordered,bindW,certW]
  exact ⟨edgeW r,sortW r.toRoom _⟩

end Width
end LinearZero.GridPath.Meter.Serial.Code
