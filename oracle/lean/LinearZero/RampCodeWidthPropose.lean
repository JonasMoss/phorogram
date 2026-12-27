module

public import LinearZero.RampCodeWidthPlace

@[expose] public section
namespace LinearZero.GridPath.Meter.Serial.Code
namespace Width
open Adaptive Scan.Q
variable {α β : Type} {n b k j D : ℕ} {Y : Fin n → ℚ}


variable {W : ℕ}
variable {L : ℕ} {a z : Mark}

theorem firstWH (r : Room Y L W) : Fits W (firstP Y) ∧ H (out (firstP Y)) ≤ L := by
  have h (x) (hx : x ∈ List.ofFn Y) : H x ≤ L := by
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
    exact r.obs i
  have := r.many
  have := r.big
  simp only [firstP,bindW,pureW,and_true,out_bind,out_pure]
  exact ⟨extremaW (by omega) h (by omega),(extremaH (by omega) h).1⟩

def pin (x z t : ℚ) :=
  branch (out (le 0 x) && out (less x z) && out (le z 1))
    (fun _ => sub z x) (fun _ => pure t)

theorem pinWH {x z t : ℚ} (hx : H x ≤ L) (hz : H z ≤ L) (ht : H t ≤ 3*L)
    (hp : 0 ≤ t) (hl : 64 ≤ L) (hw : 1000*L ≤ W) :
    Fits W (pin x z t) ∧ H (out (pin x z t)) ≤ 3*L ∧ 0 ≤ out (pin x z t) := by
  unfold pin branch
  split
  · rename_i h
    simp only [less_out,Bool.and_eq_true,decide_eq_true_eq] at h
    rw [sub_out]
    exact ⟨subW (by omega),(subH ..).trans (by omega),sub_nonneg.mpr h.1.2.le⟩
  · exact ⟨pureW _,ht,hp⟩

set_option maxHeartbeats 800000 in
theorem proposeW (r : Room Y L W) (hn : 0 < n) (e : Edge Y) (hb : b ≤ L) (hd : D.size ≤ 5*L) :
    Fits W (propose hn b D Y e) := by
  have he := edgeOK r e
  have ha := he.1.1
  have hz := he.2.1.1
  have hi := he.1.2
  have := r.many
  have := r.big
  have h := searchRoom r hn e hb
  let job := runJobs hn Y e
  have ht : H (e.val.2.1.1-e.val.1.1) ≤ 3*L := (subH ..).trans (by omega)
  have hp : 0 ≤ e.val.2.1.1-e.val.1.1 := job.pos
  obtain ⟨hw,hs⟩ := anchoredWH job h hn ht hp
  simp -implicitDefEqProofs only [propose,bindW,jobData_out,sub_out,nnW,Nat.size_zero]
  refine ⟨dataW r hn e,subW (by omega),hw,placeW r he hd hs ?_,⟨by omega,by omega⟩,?_⟩
  · simpa using ha
  split
  · obtain ⟨hf,hx⟩ := firstWH r
    obtain ⟨hc,hu,hp'⟩ := pinWH hx hz ht hp r.many r.big
    obtain ⟨hy,hv⟩ := anchoredWH job h hn hu hp'
    have hm := h.mass ⟨0,hn⟩
    have := twoH
    have hf' : H (2*job.data.p ⟨0,hn⟩) ≤ 160*L :=
      (mulH ..).trans (by unfold job; omega)
    obtain ⟨hk,hl⟩ := widthsWH h hf'
    simp -implicitDefEqProofs only [bindW,mul_out,widthsAt_out,pureW]
    refine ⟨hf,leW (by rw [zeroH]; omega),lessW (by omega),leW (by rw [oneH]; omega),
      hc,hy,placeW r he hd hv ?_,mulW (by omega),hk,placeW r he hd hl ?_,
      lessW (by rw [zeroH]; omega),trivial⟩
    · simpa using hx
    · simp
  · exact pureW _

end Width
end LinearZero.GridPath.Meter.Serial.Code
