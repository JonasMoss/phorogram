module

public import LinearZero.RampCodeWidthLoss
public import LinearZero.RampCodeWidthLoops

@[expose] public section
namespace LinearZero.GridPath.Meter.Serial.Code
namespace Width
open Adaptive Scan.Q
variable {α β : Type} {n b k j D : ℕ} {Y : Fin n → ℚ}


variable {W : ℕ}

open LossBits

variable {X : Fin n → ℝ} {E : List Arc}

theorem tickW {a : Tick} (ha : a.1 ≤ D ∧ a.2 ≤ n) (hn : 0 < n) :
    a.1.size ≤ lossWidth n D ∧ a.2.size ≤ lossWidth n D := by
  have := Nat.size_le_size ha.1
  have := Nat.size_le_size ha.2
  have := baseW hn D
  unfold lossWidth
  omega

theorem bestW (g : Good X D E) {v : Tick} (hv : v.1 ≤ D ∧ v.2 ≤ n)
    {rs : List Row} (hr : ∀ r ∈ rs, Walk E r) :
    Fits (lossWidth n D) (best n D v rs) := by
  induction rs with
  | nil => exact pureW _
  | cons r rs ih =>
    have ht (s : Row) (h : s ∈ rs) := hr s (List.mem_cons_of_mem r h)
    have ha := ((hr r List.mem_cons_self).valid g).1
    have hw := tickW (ha.bound r.last (by simp [Row.knots])) g.hn
    have hw' := tickW hv g.hn
    simp -implicitDefEqProofs only [best,bindW,best_out]
    refine ⟨ih ht,?_,?_⟩
    · simp only [sameTick,bindW,nnW,pureW]; tauto
    split
    · cases hp : pick n D v rs with
      | none => exact pureW _
      | some s =>
        have hb := ((ht s (pick_mem hp).1).valid g).1
        simp only [bindW,loss_out]
        exact ⟨lossW g.hn g.hd _ ha,lossW g.hn g.hd _ hb,
          cheaperW (w := budget n D+1) (eval_bits g.hn g.hd ha) (eval_bits g.hn g.hd hb)
            le_rfl,pureW _⟩
    · exact pureW _

theorem layersW (g : Good X D E) (k : ℕ) : Fits (lossWidth n D) (layersP n D E k) := by
  induction k with
  | zero => exact pureW _
  | succ k ih =>
    simp -implicitDefEqProofs only [layersP,bindW,layersP_out,pureW,and_true]
    refine ⟨ih,eachW ?_⟩
    intro a ha
    simp only [bindW,pureW,and_true]
    exact bestW g ((g.valid a ha).bound a.src List.mem_cons_self) (fun _ h => rows h)

theorem countsW (l : List ℕ) (hl : ∀ i ∈ l, i.size ≤ W) : Fits W (countsP l) := by
  induction l using countsP.induct with
  | case1 i j l ih =>
    have ht (k) (h : k ∈ j::l) := hl k (List.mem_cons_of_mem i h)
    have hi := hl i List.mem_cons_self
    have hj := ht j List.mem_cons_self
    simp only [countsP,bindW,ltW]
    refine ⟨ih ht,⟨hi,hj⟩,?_⟩
    split
    · simp only [bindW,issueW,pureW]; tauto
    · exact pureW _
  | case2 l h =>
    rw [countsP] <;> try assumption
    exact pureW _

theorem finishW (g : Good X D E) : Fits (lossWidth n D) (finishP n D E) := by
  simp -implicitDefEqProofs only [finishP,bindW,layersP_out,best_out]
  refine ⟨layersW g _,bestW g ⟨le_rfl,le_rfl⟩ (fun _ h => rows h),?_⟩
  cases hp : pick n D (D,n) (table n D E n) with
  | none => exact pureW _
  | some r =>
    have hv := ((rows (pick_mem hp).1).valid g).1
    obtain ⟨ha,hb⟩ := eval_bits g.hn g.hd hv
    simp only [bindW,loss_out,pureW,and_true]
    refine ⟨lossW g.hn g.hd _ hv,normW ?_ ?_ ?_,countsW _ ?_⟩
    · unfold lossWidth; omega
    · unfold lossWidth; omega
    · unfold lossWidth; omega
    intro i hi
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hi
    exact (tickW (hv.bound x hx) g.hn).2


theorem lcmSize (hy : Query Y D) (l : List (Fin n)) : (out (lcmP Y l)).size ≤ D.size := by
  rw [lcmP_out]
  exact Nat.size_le_size (Nat.le_of_dvd hy.pos (Finset.lcm_dvd (fun i _ => hy.grid i)))

theorem lcmW (hy : Query Y D) (l : List (Fin n)) : Fits (D.size+D.size) (lcmP Y l) := by
  induction l with
  | nil => exact pureW _
  | cons i l ih =>
    have ha := Nat.size_le_size (Nat.le_of_dvd hy.pos (hy.grid i))
    have hb := lcmSize hy l
    have hg := Nat.size_le_size (Nat.gcd_le_left (out (lcmP Y l)) (Y i).den_pos)
    simp -implicitDefEqProofs only [lcmP,bindW,issueW,issue_out,Op.eval]
    exact ⟨ih,⟨by omega,by omega⟩,⟨by omega,by omega⟩,
      quotientW ((sizeMul ..).trans (Nat.add_le_add ha hb)) (by omega)⟩

theorem scaleSize (hy : Query Y D) (b : ℕ) : (scale b Y).size ≤ 12+n+b+D.size := by
  rw [← scaleP_out]
  simp only [scaleP,out_bind,issue_out,Op.eval,pow_out]
  refine (sizeMul ..).trans (Nat.add_le_add ?_ (lcmSize hy _))
  rw [Nat.size_pow]
  have := Nat.log_le_self 2 n
  omega

theorem scaleW (hy : Query Y D) (b : ℕ) : Fits (2*(12+n+b+D.size)) (scaleP b Y) := by
  have h := Nat.log_le_self 2 n
  have ht : Nat.size 2 = 2 := rfl
  simp only [scaleP,bindW,issueW,pow_out,Nat.size_pow]
  exact ⟨(powW _ _ (by rw [ht]; omega)).1,(lcmW hy _).mono (by omega),by omega,
    (lcmSize hy _).trans (by omega)⟩

theorem finish_query (hn : 0 < n) (hy : Query Y (denom n j)) (G : Builder n) :
    Fits (64*(span n j)^2)
      (finishP n (scale (bits n j) Y) (arcs G (bits n j) Y)) := by
  have hsp : spaced Y 0 := by
    intro i
    refine ⟨(hy.inside i).1,by simpa using (hy.inside i).2,?_⟩
    intro k hk
    exact abs_pos.mpr (sub_ne_zero.mpr (fun eq => hk (hy.inj eq.symm)))
  apply (finishW (good hn hsp G _)).mono
  unfold lossWidth budget span
  have hs := scaleSize hy (bits n j)
  have hd := denom_size hn j
  have hsize : n.size ≤ n := Nat.size_le.mpr Nat.lt_two_pow_self
  grw [hsize,hs,hd]
  ring_nf
  omega

end Width
end LinearZero.GridPath.Meter.Serial.Code
