module

public import LinearZero.RampCodeWidthData

@[expose] public section
namespace LinearZero.GridPath.Meter.Serial.Code
namespace Width
open Adaptive Scan.Q
variable {α β : Type} {n b k j D : ℕ} {Y : Fin n → ℚ}


variable {W : ℕ}
variable {L : ℕ} {a z : Mark}

theorem sumWH {l : List ℚ} {m : ℕ} (h : ∀ x ∈ l, H x ≤ m) (hw : 1+l.length*(m+1) ≤ W) :
    Fits W (sumQ l) ∧ H l.sum ≤ 1+l.length*(m+1) := by
  induction l with
  | nil => exact ⟨pureW _,by simp [zeroH]⟩
  | cons a l ih =>
    rw [List.length_cons,Nat.succ_mul] at hw
    obtain ⟨hp,hq⟩ := ih (fun x hx => h _ (List.mem_cons_of_mem _ hx)) (by omega)
    have := h _ List.mem_cons_self
    simp only [sumQ,bindW,sumQ_out,List.sum_cons,List.length_cons,Nat.succ_mul l.length]
    exact ⟨⟨hp,addW (by omega)⟩,(addH ..).trans (by omega)⟩

theorem partialWH {l : List ℚ} (h : ∀ x ∈ l, H x ≤ 200*L) (hl : l.length ≤ L)
    (hw : 1000*L*L ≤ W) (hm : 64 ≤ L) :
    Fits W (sumQ l) ∧ H l.sum ≤ 202*L*L := by
  have hs : 1+l.length*(200*L+1) ≤ 202*L*L := by
    grw [hl]
    nlinarith
  have hr : 202*L*L ≤ W := (by gcongr; decide : 202*L*L ≤ 1000*L*L).trans hw
  obtain ⟨ha,hb⟩ := sumWH h (hs.trans hr)
  exact ⟨ha,hb.trans hs⟩

theorem extraRoom (hm : 64 ≤ L) (hw : 1000*L*L ≤ W) : 202*L*L+1000*L ≤ W := by
  apply le_trans _ hw
  nlinarith

variable {d : Approx.Data n} {t l u : ℚ}

def Intervals (d : Approx.Data n) (b L : ℕ) (t : ℚ) (k : ℕ) (l u : ℚ) :=
  ∀ p ∈ Approx.Bits.calls d b t k l u, H p.1 ≤ 70*L ∧ H p.2 ≤ 70*L

theorem intervals {m : ℕ} (r : SearchRoom d b L W) (hn : 0 < n) (job : Job n m)
    (hd : job.data = d) (ht : H t ≤ 3*L) (hp : 0 ≤ t) :
    Intervals d b L t (Approx.Run.steps n b) (1/(n:ℚ)^2) 25 := by
  subst d
  have hb : Approx.Bits.budget n b (Approx.Bits.lengthBits t) ≤ 70*L := by
    have := r.many
    have := r.prec
    have := r.count
    have : Nat.clog 2 n ≤ n := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
    change Approx.Bits.budget n b (H t) ≤ _
    unfold Approx.Bits.budget Approx.Bits.word
    omega
  intro p h
  obtain ⟨s,rfl,hs⟩ := (Approx.Bits.rational_calls hn job.masses job.offsets job.small hp b).2 p h
  exact ⟨(max_le_iff.mpr hs.lo).trans hb,(max_le_iff.mpr hs.hi).trans hb⟩

theorem midpointWH (hl : H l ≤ 70*L) (hu : H u ≤ 70*L)
    (hm : 64 ≤ L) (hw : 1000*L ≤ W) :
    Fits W (midpoint l u) ∧ H ((l+u)/2) ≤ 160*L := by
  have := addH l u
  have := twoH
  simp only [midpoint,bindW,add_out]
  exact ⟨⟨addW (by omega),divW (by omega)⟩,(divH ..).trans (by omega)⟩

end Width
end LinearZero.GridPath.Meter.Serial.Code
