module

public import LinearZero.RampCodeWidthBisect

@[expose] public section
namespace LinearZero.GridPath.Meter.Serial.Code
namespace Width
open Adaptive Scan.Q
variable {α β : Type} {n b k j D : ℕ} {Y : Fin n → ℚ}


variable {W : ℕ}
variable {L : ℕ} {a z : Mark}

theorem tickWH {x : ℚ} (h : H x+H D+1 ≤ W) :
    Fits W (tickP D x) ∧ (out (tickP D x)).size ≤ W := by
  have hv := (mulH x D).trans h
  simp only [tickP,bindW,out_bind,mul_out,floorQ_out]
  exact ⟨⟨mulW h,(issueW ..).mpr ⟨(sizeInt _).trans ((numH _).trans hv),
    (denH _).trans hv⟩⟩,(floorH _).trans hv⟩

theorem iteH {x y : ℚ} (p : Prop) [Decidable p] (hx : H x ≤ L) (hy : H y ≤ L) :
    H (if p then x else y) ≤ L := by split <;> assumption

theorem projectWH (r : Room Y L W) (ha : MarkOK L a) (hz : MarkOK L z)
    (hk : k.size ≤ L) (hd : D.size ≤ 5*L) {x : ℚ} (hx : H x ≤ 202*L*L+2*L) :
    Fits W (projectP Y D a z k x) ∧ (out (projectP Y D a z k x)).size ≤ W := by
  have := extraRoom r.many r.space
  have := r.many
  have := castH D
  obtain ⟨hu,hv⟩ := boundsH r ha hz k
  simp -implicitDefEqProofs only [projectP,bindW,out_bind,boundsP_out]
  have hm := iteH (out (le (bounds Y a z k).2 x) = true) (hv.trans (by omega)) hx
  have hg := iteH (out (le (bounds Y a z k).1
    (if out (le (bounds Y a z k).2 x) then (bounds Y a z k).2 else x)) = true)
    hm (hu.trans (by omega))
  have aux {q : ℚ} (hq : H q ≤ 202*L*L+2*L) := tickWH (x := q) (D := D) (by omega : H q+H D+1 ≤ W)
  have ht := aux hg
  exact ⟨⟨boundsW r ha hz hk,leW (by omega),leW (by omega),ht.1⟩,ht.2⟩

theorem cutWH (r : Room Y L W) {e : Key} (he : KeyOK L e) (hd : D.size ≤ 5*L)
    {w : Fin n → ℚ} (hw : ∀ i, H (w i) ≤ 200*L) (i : ℕ) (hk : k.size ≤ L) :
    Fits W (cutP Y D e (List.ofFn w) i k) ∧ (out (cutP Y D e (List.ofFn w) i k)).size ≤ W := by
  obtain ⟨hs,hh⟩ := partialWH (l := (List.ofFn w).drop i) (L := L)
    (fun x hx => by
      obtain ⟨a,rfl⟩ := List.mem_ofFn.mp (List.mem_of_mem_drop hx)
      exact hw a)
    (by rw [List.length_drop,List.length_ofFn]; exact (Nat.sub_le ..).trans r.count) r.space r.many
  have := he.2.1.1
  have := r.many
  have := extraRoom r.many r.space
  have hp := projectWH r he.1 he.2.1 hk hd (x := e.2.1.1-((List.ofFn w).drop i).sum)
    ((subH ..).trans (by omega))
  simp -implicitDefEqProofs only [cutP,bindW,out_bind,sub_out,sumQ_out]
  exact ⟨⟨hs,subW (by omega),hp.1⟩,hp.2⟩

theorem placeW (r : Room Y L W) {e : Key} (he : KeyOK L e) (hd : D.size ≤ 5*L)
    {w : Fin n → ℚ} (hw : ∀ i, H (w i) ≤ 200*L) {o : Option ℚ} (ho : ∀ x ∈ o, H x ≤ L) :
    Fits W (placeP D Y e o w) := by
  have := r.many
  have := r.big
  have := castH D
  have ht (x : ℚ) (hx : H x ≤ L) := tickWH (x := x) (D := D) (by omega : H x+H D+1 ≤ W)
  have hm : Fits W (each (fun p : ℕ × ℕ => do
      return (← cutP Y D e (List.ofFn w) (p.2+1) p.1,p.1)) e.2.2.zipIdx) := by
    refine eachW fun p hp => bindW.mpr ⟨?_,pureW _⟩
    exact (cutWH r he hd hw _ (he.2.2 p.1 (List.fst_mem_of_mem_zipIdx hp))).1
  have ha := (ht _ he.1.1).1
  have hz := (ht _ he.2.1.1).1
  have hi := he.1.2
  cases o with
  | some x =>
    have hx := ht x (ho x (by simp))
    simp -implicitDefEqProofs only [placeP,bindW,pureW,nnW,ltW,Nat.size_zero]
    exact ⟨hm,hx.1,⟨by omega,by omega⟩,⟨by omega,hx.2⟩,ha,hz,trivial⟩
  | none =>
    have hx := cutWH r he hd hw 0 (k := 0) (Nat.zero_le _)
    simp -implicitDefEqProofs only [placeP,bindW,pureW,out_pure,nnW,ltW,nleW,
      Nat.size_zero,Nat.size_one]
    refine ⟨hm,hx.1,⟨by omega,hx.2⟩,trivial,⟨by omega,by omega⟩,⟨by omega,?_⟩,ha,hz,trivial⟩
    split
    · exact hx.2
    · rw [Nat.size_one]; omega

end Width
end LinearZero.GridPath.Meter.Serial.Code
