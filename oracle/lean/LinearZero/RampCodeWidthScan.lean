module

public import LinearZero.RampCodeWidthValid

@[expose] public section
namespace LinearZero.GridPath.Meter.Serial.Code
namespace Width
open Adaptive Scan.Q
variable {α β : Type} {n b k j D : ℕ} {Y : Fin n → ℚ}


variable {W : ℕ}
variable {L : ℕ} {a z : Mark}

theorem twoH : H 2 = 2 := by norm_num [H]; rfl
theorem fourH : H 4 = 3 := by norm_num [H]; rfl
theorem sixteenH : H 16 = 5 := by norm_num [H]; rfl
theorem c512 : H 512 = 10 := by norm_num [H]; rfl

theorem natH (x : ℕ) : H x ≤ x+1 :=
  (castH x).trans (Nat.succ_le_succ (Nat.size_le.mpr Nat.lt_two_pow_self))

theorem rootW {x : ℚ} (h : H x ≤ W) : Fits W (rootQ x) :=
  (issueW ..).mpr ⟨(sizeInt _).trans ((numH x).trans h),(denH _).trans h⟩

theorem floorH (x : ℚ) : (⌊x⌋₊).size ≤ H x := by
  rw [floor_eq]
  exact (Nat.size_le_size (Nat.div_le_self ..)).trans ((sizeInt _).trans (numH _))

theorem rootH (x : ℚ) : H (Nat.sqrt ⌊x⌋₊) ≤ H x+1 :=
  (castH _).trans (Nat.succ_le_succ ((Nat.size_le_size (Nat.sqrt_le_self _)).trans (floorH _)))

theorem meshWH (r : Room Y L W) : Fits W (meshP n) ∧ H (mesh n) ≤ 3*L := by
  have := r.big
  have := r.many
  have := r.count
  have := natH n
  have := divH 1 n
  have := oneH
  have := sixteenH
  have := mulH (1/n) (1/n)
  simp only [meshP,mesh,bindW,div_out,mul_out,pow_two]
  exact ⟨⟨divW (by omega),mulW (by omega),divW (by omega)⟩,(divH ..).trans (by omega)⟩

theorem shareWH (r : Room Y L W) {i : ℕ} (hi : i ≤ j) (hj : j ≤ n) :
    Fits W (shareP n i j) ∧ H (share n i j) ≤ 5*L := by
  have := r.big
  have := r.many
  have := r.count
  have := natH n
  have := natH i
  have := natH j
  have := divH i n
  have := divH j n
  simp only [shareP,share,bindW,div_out]
  exact ⟨⟨divW (by omega),divW (by omega),subW (by omega)⟩,(subH ..).trans (by omega)⟩

theorem bodyWH {t u q : ℚ} (ht : H t ≤ 6*L) (hu : H u ≤ L) (hq : H q ≤ 5*L)
    (hl : 64 ≤ L) (hw : 1000*L ≤ W) :
    Fits W (widthBody t u q) ∧ H (out (widthBody t u q)) ≤ 40*L := by
  have := twoH
  have := divH q t
  have := mulH 2 q
  have := subH u (2*q)
  have := mulH (q/t) (q/t)
  have := divH (q/t*(q/t)) (u-2*q)
  have := rootH (q/t*(q/t)/(u-2*q))
  simp -implicitDefEqProofs only [widthBody,bindW,out_bind,div_out,mul_out,sub_out,rootQ_out]
  exact ⟨⟨divW (by omega),mulW (by omega),subW (by omega),mulW (by omega),divW (by omega),
    rootW (by omega),mulW (by omega)⟩,(mulH ..).trans (by omega)⟩

theorem widthWH (r : Room Y L W) {u q : ℚ} (hu : H u ≤ L) (hq : H q ≤ 5*L) :
    Fits W (widthP n u q) ∧ H (width n u q) ≤ 40*L := by
  have := r.big
  have := r.many
  have := r.count
  have := natH n
  have := (meshWH r).2
  have := mulH 512 n
  have := c512
  have := twoH
  have := zeroH
  have := mulH 2 q
  have ht := divH (mesh n) (512*n)
  rw [← widthP_out]
  simp -implicitDefEqProofs only [widthP,bindW,out_bind,meshP_out,div_out,mul_out]
  have hb := bodyWH (t := mesh n / (512*n)) (by omega) hu hq r.many r.big
  refine ⟨⟨(meshWH r).1,mulW (by omega),divW (by omega),leW (by omega),mulW (by omega),
    leW (by omega),?_⟩,?_⟩
  · split
    · exact hb.1
    · exact pureW _
  · split
    · exact hb.2
    · rw [out_pure]; omega

theorem trialW (r : Room Y L W) {R U : ℚ} (hr : H R ≤ L) (hu : H U ≤ L) {i : ℕ}
    (hi : i ≤ j) (hj : j ≤ n) : Fits W (trial Y j R U i) := by
  have := r.big
  have := r.many
  have := r.count
  have := twoH
  obtain ⟨ha,hq⟩ := shareWH r hi hj
  obtain ⟨hb,hv⟩ := widthWH r hu hq
  have := subH R (width n U (share n i j))
  have := mulH 2 (share n i j)
  have := subH U (2*share n i j)
  have := (meshWH r).2
  simp -implicitDefEqProofs only [trial,someAt,bindW,shareP_out,widthP_out,sub_out,
    mul_out,meshP_out,pureW,and_true]
  refine ⟨ha,hb,subW (by omega),mulW (by omega),subW (by omega),(meshWH r).1,eachW ?_⟩
  intro x hx
  have hs : H x ≤ 42*L := by
    rcases List.mem_cons.mp hx with rfl|h
    · omega
    obtain ⟨k,rfl⟩ := List.mem_ofFn.mp h
    have := r.obs k
    omega
  have : i.size ≤ i := Nat.size_le.mpr Nat.lt_two_pow_self
  have := subH (R-width n U (share n i j)) x
  have := mulH (U-2*share n i j) (R-width n U (share n i j)-x)
  simp only [bindW,mul_out,sub_out,pureW]
  exact ⟨insideW r (by omega) (by omega),leW (by omega),subW (by omega),
    mulW (by omega),leW (by omega),trivial⟩

end Width
end LinearZero.GridPath.Meter.Serial.Code
