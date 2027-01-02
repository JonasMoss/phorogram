module

public import LinearZero.RampCodeWidthScan

@[expose] public section
namespace LinearZero.GridPath.Meter.Serial.Code
namespace Width
open Adaptive Scan.Q
variable {α β : Type} {n b k j D : ℕ} {Y : Fin n → ℚ}


variable {W : ℕ}
variable {L : ℕ} {a z : Mark}

open Scan.Q.Bits

theorem seekW (r : Room Y L W) {R U : ℚ} (hr : H R ≤ L) (hu : H U ≤ L)
    (hj : j ≤ n) (hk : k ≤ j) : Fits W (seek Y j R U k) := by
  induction k with
  | zero => exact pureW _
  | succ k ih =>
    simp only [seek,bindW]
    refine ⟨trialW r hr hu hk hj,?_⟩
    split
    · exact pureW _
    · exact ih (by omega)

structure ScanRoom (Y : Fin n → ℚ) (L W : ℕ) extends Room Y L W where
  hn : 0 < n
  d : ℕ
  data : Query Y d
  cap : Scan.Q.Bits.bits n d.size ≤ L

theorem stateW (r : ScanRoom Y L W) {b : Start} (hb : b ∈ starts Y)
    {t : State} (ht : t ∈ Scan.Q.Bits.visits Y b) :
    t.j ≤ n ∧ H t.R ≤ L ∧ H t.U ≤ L := by
  have hx (i : Fin n) := Set.Ioo_subset_Icc_self (r.data.inside i)
  obtain ⟨f,hv⟩ := visit_valid r.hn hx hb ht
  have h := (scan_bits_shared r.hn hx r.data.pos r.data.grid hb ht (Nat.zero_le _)).2.2
    _ (Finset.mem_insert_self ..)
  exact ⟨hv.count,(max_le_iff.mpr (h t.R (by simp [operands]))).trans r.cap,
    (max_le_iff.mpr (h t.U (by simp [operands]))).trans r.cap⟩

theorem decodeW (r : ScanRoom Y L W) {b : Start} (hb : b ∈ starts Y) (k : ℕ) (s : State)
    (hs : ∀ t ∈ trace Y k s, t ∈ Scan.Q.Bits.visits Y b) :
    Fits W (decodeP Y k s.j s.R s.U) := by
  induction k generalizing s with
  | zero => exact pureW _
  | succ k ih =>
    have h := hs s (by simp [trace])
    obtain ⟨hj,hr,hu⟩ := stateW r hb h
    have ht := ih (s.next Y) (fun t ht => hs t (by simp [trace,ht]))
    have hi := chosen_le s Y
    obtain ⟨ha,hq⟩ := shareWH r.toRoom hi hj
    obtain ⟨hv,hw⟩ := widthWH r.toRoom hu hq
    have := fourH
    have := mulH 4 (share n (s.chosen Y) s.j)
    have := r.many
    have := r.toRoom.big
    have := r.count
    have : s.j.size ≤ s.j := Nat.size_le.mpr Nat.lt_two_pow_self
    simp -implicitDefEqProofs only [decodeP,bindW,issueW,issue_out,Op.eval,seek_out,shareP_out,
      widthP_out,mul_out,sub_out,pureW,and_true,Nat.size_one]
    rw [show Nat.findGreatest (passes Y s.j s.R s.U) (s.j-1) = s.chosen Y from rfl]
    exact ⟨⟨by omega,by omega⟩,seekW r.toRoom hr hu hj (Nat.sub_le ..),ha,hv,subW (by omega),
      mulW (by omega),subW (by omega),ht⟩

theorem endOK (r : Room Y L W) (ha : a ∈ ends Y) : MarkOK L a := by
  refine ⟨?_,(Nat.size_le.mpr Nat.lt_two_pow_self).trans ((Count.endRank ha).trans r.count)⟩
  rcases Finset.mem_insert.mp ha with rfl|h
  · exact (show H 1 ≤ L by rw [oneH]; have := r.many; omega)
  rcases Finset.mem_union.mp h with h|h <;>
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h <;> exact r.obs i

theorem endW (r : Room Y L W) : Fits W (endList Y) := by
  have := r.big
  have := r.many
  simp only [endList,bindW,pureW,and_true]
  constructor <;> apply eachW <;> intro i _ <;> simp only [bindW,pureW,and_true]
  · exact rankW r (fun k => lessW (by have := r.obs i; have := r.obs k; omega))
  · exact rankW r (fun k => leW (by have := r.obs i; have := r.obs k; omega))

theorem recordW (r : ScanRoom Y L W) {es : List Mark} (he : es.toFinset = ends Y) :
    Fits W (recordList Y es) := by
  have := r.many
  have := r.count
  have := r.toRoom.big
  have := (meshWH r.toRoom).2
  have := twoH
  have : Nat.size 864 = 10 := by decide
  have := sizeSquare n
  have := sizeMul 864 (n^2)
  have : n.size ≤ n := Nat.size_le.mpr Nat.lt_two_pow_self
  simp -implicitDefEqProofs only [recordList,bindW,issueW,issue_out,Op.eval,pow_out,meshP_out,
    div_out,Nat.size_one]
  refine ⟨(meshWH r.toRoom).1,divW (by omega),(powW _ _ (by omega)).1,
    ⟨by omega,by omega⟩,⟨by omega,by omega⟩,eachW ?_⟩
  intro e hx
  obtain ⟨ha,hb⟩ := List.mem_product.mp hx
  obtain ⟨hi,hk⟩ := List.mem_product.mp hb
  have hb : e ∈ starts Y := Finset.mem_product.mpr
    ⟨by rw [← he,List.mem_toFinset]; exact ha,
      Finset.mem_product.mpr ⟨Finset.mem_range.mpr (List.mem_range.mp hi),
        Finset.mem_range.mpr (List.mem_range.mp hk)⟩⟩
  have hix : e.2.1.size ≤ (864*n^2).size := Nat.size_le_size (Nat.le_of_lt_succ (List.mem_range.mp hi))
  have := castH e.2.1
  have := divH (mesh n) 2
  simp only [bindW,pureW,and_true,mul_out]
  exact ⟨mulW (by omega),decodeW r hb e.2.2 (initial n e) (fun _ h => h)⟩

end Width
end LinearZero.GridPath.Meter.Serial.Code
