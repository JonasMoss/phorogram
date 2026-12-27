module

public import LinearZero.RampCodeWidthSum

@[expose] public section
namespace LinearZero.GridPath.Meter.Serial.Code
namespace Width
open Adaptive Scan.Q
variable {α β : Type} {n b k j D : ℕ} {Y : Fin n → ℚ}


variable {W : ℕ}
variable {L : ℕ} {a z : Mark}

variable {d : Approx.Data n} {t l u : ℚ}

set_option maxHeartbeats 800000 in
theorem bisectWH (r : SearchRoom d b L W) (ht : H t ≤ 3*L)
    (h : Intervals d b L t k l u) :
    Fits W (bisect d b t k l u) ∧ H (d.search b t k l u) ≤ 160*L := by
  induction k generalizing l u with
  | zero =>
    obtain ⟨hl,hu⟩ := h (l,u) (by simp [Approx.Bits.calls])
    exact midpointWH hl hu r.many r.big
  | succ k ih =>
    obtain ⟨hl,hu⟩ := h (l,u) (by simp [Approx.Bits.calls])
    change H l ≤ 70*L at hl
    change H u ≤ 70*L at hu
    obtain ⟨hm,hx⟩ := midpointWH hl hu r.many r.big
    obtain ⟨ha,hv⟩ := widthsWH r hx
    obtain ⟨hs,hsum⟩ := partialWH (l := List.ofFn (d.width b ((l+u)/2))) (L := L)
      (by intro x hx; obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx; exact hv i)
      (by rw [List.length_ofFn]; exact r.count) r.space r.many
    rw [List.sum_ofFn] at hsum
    obtain ⟨hr,hh⟩ := resWH r
    have hw := extraRoom r.many r.space
    have := r.big
    have := r.many
    have := r.count
    have := natH n
    have := oneH
    have := subH u l
    have hn : n.size ≤ n := Nat.size_le.mpr Nat.lt_two_pow_self
    have h3 := (powW n 3 le_rfl).2
    have hc := castH (n^3)
    rw [Nat.cast_pow] at hc
    have := mulH (u-l) ((n:ℚ)^3)
    have := divH 1 (Approx.Data.scale n b)
    have := divH n (Approx.Data.scale n b)
    have := addH (∑ i, d.width b ((l+u)/2) i) (n / Approx.Data.scale n b)
    simp -implicitDefEqProofs only [bisect,bindW,midpoint_out,sumQ_out,widthsAt_out,List.sum_ofFn,
      res_out,sub_out,mul_out,pow_out,Nat.cast_pow,le_out,less_out,add_out,div_out,
      branch,decide_eq_true_eq,Approx.Data.search]
    simp only [and_assoc]
    refine ⟨hm,ha,hs,hr,subW (by omega),(powW _ _ (by omega)).1,mulW (by omega),
      divW (by omega),leW (by omega),lessW (by omega),divW (by omega),
      addW (by omega),lessW (by omega),?_⟩
    unfold Intervals at h
    simp only [Approx.Bits.calls,List.mem_cons] at h
    split
    · exact ⟨pureW _,hx⟩
    · rename_i h1
      rw [ite_eq_right h1] at h
      split
      · rename_i h2
        rw [ite_eq_left h2] at h
        exact ih (fun _ hp => h _ (.inr hp))
      · rename_i h2
        rw [ite_eq_right h2] at h
        split
        · rename_i h3'
          rw [ite_eq_left h3'] at h
          exact ih (fun _ hp => h _ (.inr hp))
        · exact ⟨pureW _,hx⟩


theorem anchoredWH {m : ℕ} (job : Job n m) (r : SearchRoom job.data b L W)
    (hn : 0 < n) (ht : H t ≤ 3*L) (hp : 0 ≤ t) :
    Fits W (anchored job.data b t) ∧ ∀ i, H (out (anchored job.data b t) i) ≤ 200*L := by
  obtain ⟨hs,hx⟩ := bisectWH r ht (intervals r hn job rfl ht hp)
  have := r.many
  have := r.count
  have := r.big
  have := natH n
  have := mulH n n
  have := oneH
  simp -implicitDefEqProofs only [anchored,bindW,out_bind,mul_out,div_out,bisect_out,widthsAt_out,
    ← pow_two]
  exact ⟨⟨mulW (by omega),divW (by rw [pow_two]; omega),hs,(widthsWH r hx).1⟩,(widthsWH r hx).2⟩

end Width
end LinearZero.GridPath.Meter.Serial.Code
