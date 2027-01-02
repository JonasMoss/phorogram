module

public import LinearZero.RampCodeWidthRound

@[expose] public section
namespace LinearZero.GridPath.Meter.Serial.Code
namespace Width
open Adaptive Scan.Q
variable {α β : Type} {n b k j D : ℕ} {Y : Fin n → ℚ}


variable {W : ℕ}
variable {L : ℕ} {a z : Mark}

structure Room (Y : Fin n → ℚ) (L W : ℕ) : Prop where
  many : 64 ≤ L
  count : n ≤ L
  space : 1000*L*L ≤ W
  obs : ∀ i, H (Y i) ≤ L

theorem Room.big (r : Room Y L W) : 1000*L ≤ W :=
  (Nat.le_mul_of_pos_right _ (by have := r.many; omega : 0 < L)).trans r.space

def MarkOK (L : ℕ) (a : Mark) := H a.1 ≤ L ∧ a.2.size ≤ L

theorem rankW (r : Room Y L W) {q : ℚ} {cmp : ℚ → ℚ → P Bool}
    (hc : ∀ i, Fits W (cmp (Y i) q)) : Fits W (rank Y q cmp) := by
  have := r.many
  have := r.big
  simp only [rank,bindW,keep_out]
  refine ⟨keepW (fun i _ => hc i),lengthW (by omega) ?_⟩
  refine (Nat.size_le_size (List.length_filter_le ..)).trans ?_
  rw [List.length_finRange]
  exact (Nat.size_le.mpr Nat.lt_two_pow_self).trans (r.count.trans (by omega))

theorem insideW (r : Room Y L W) {q : ℚ} {i : ℕ}
    (hq : H q ≤ 100*L) (hi : i.size ≤ 100*L) : Fits W (inside Y q i) := by
  have := r.many
  have := r.big
  have hr (cmp : ℚ → ℚ → P Bool) : (out (rank Y q cmp)).size ≤ W := by
    simp only [rank,out_bind,lengthP_out,keep_out]
    refine (Nat.size_le_size (List.length_filter_le ..)).trans ?_
    rw [List.length_finRange]
    exact (Nat.size_le.mpr Nat.lt_two_pow_self).trans (r.count.trans (by omega))
  simp only [inside,bindW,pureW,nleW]
  exact ⟨rankW r (fun k => lessW (by have := r.obs k; omega)),⟨hr _,by omega⟩,
    rankW r (fun k => leW (by have := r.obs k; omega)),⟨by omega,hr _⟩,trivial⟩

theorem sameW {x y : ℚ} (h : H x+H y+1 ≤ W) : Fits W (sameQ x y) := by
  simp only [sameQ,bindW,pureW]
  exact ⟨lessW h,lessW (by omega),trivial⟩

theorem markW (ha : MarkOK L a) (hz : MarkOK L z) (h : 2*L+1 ≤ W) :
    Fits W (sameMark a z) := by
  unfold MarkOK at ha hz
  simp only [sameMark,bindW,nnW,pureW]
  exact ⟨sameW (by omega),⟨by omega,by omega⟩,trivial⟩

theorem extremaH {l : List ℚ} (h : 1 ≤ L) (hl : ∀ x ∈ l, H x ≤ L) :
    H (out (extrema l)).1 ≤ L ∧ H (out (extrema l)).2 ≤ L := by
  rw [extrema_out,endsOf]
  split
  · rename_i hs
    exact ⟨hl _ (List.mem_toFinset.mp (Finset.min'_mem _ hs)),
      hl _ (List.mem_toFinset.mp (Finset.max'_mem _ hs))⟩
  · exact ⟨h,h⟩

theorem extremaW {l : List ℚ} (h : 1 ≤ L) (hl : ∀ x ∈ l, H x ≤ L) (hw : 2*L+1 ≤ W) :
    Fits W (extrema l) := by
  induction l using extrema.induct with
  | case1 | case2 => exact pureW _
  | case3 a b t ih =>
    have ht (x) (hx : x ∈ b::t) := hl x (List.mem_cons_of_mem a hx)
    have := hl a List.mem_cons_self
    have := extremaH h ht
    simp only [extrema,bindW,pureW]
    exact ⟨ih ht,leW (by omega),leW (by omega),trivial⟩

theorem choicesH (r : Room Y L W) (ha : MarkOK L a) (hz : MarkOK L z)
    {x : ℚ} (hx : x ∈ 0::1::a.1::z.1::List.ofFn Y) : H x ≤ L := by
  simp only [List.mem_cons,List.mem_ofFn] at hx
  rcases hx with rfl|rfl|rfl|rfl|⟨i,rfl⟩
  · rw [zeroH]; have := r.many; omega
  · rw [oneH]; have := r.many; omega
  · exact ha.1
  · exact hz.1
  · exact r.obs i

theorem boundsH (r : Room Y L W) (ha : MarkOK L a) (hz : MarkOK L z) (k : ℕ) :
    H (bounds Y a z k).1 ≤ L ∧ H (bounds Y a z k).2 ≤ L := by
  rw [← boundsP_out]
  simp only [boundsP,out_bind,keep_out]
  exact extremaH (by have := r.many; omega : 1 ≤ L)
    (fun _ hx => choicesH r ha hz (List.mem_filter.mp hx).1)

theorem boundsW (r : Room Y L W) (ha : MarkOK L a) (hz : MarkOK L z)
    (hk : k.size ≤ L) : Fits W (boundsP Y a z k) := by
  have := r.many
  have := r.big
  simp -implicitDefEqProofs only [boundsP,bindW,keep_out]
  refine ⟨keepW ?_,extremaW (by omega : 1 ≤ L)
    (fun _ hx => choicesH r ha hz (List.mem_filter.mp hx).1) (by omega)⟩
  intro x hx
  have := choicesH r ha hz hx
  unfold MarkOK at ha hz
  simp only [bindW,pureW,nnW,Nat.size_zero]
  exact ⟨leW (by rw [zeroH]; omega),leW (by rw [oneH]; omega),insideW r (by omega) (by omega),
    ⟨by omega,by omega⟩,sameW (by omega),⟨by omega,by omega⟩,⟨by omega,by omega⟩,
    sameW (by omega),trivial⟩

end Width
end LinearZero.GridPath.Meter.Serial.Code
