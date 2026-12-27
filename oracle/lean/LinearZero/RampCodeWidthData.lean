module

public import LinearZero.RampCodeWidthEdges

@[expose] public section
namespace LinearZero.GridPath.Meter.Serial.Code
namespace Width
open Adaptive Scan.Q
variable {α β : Type} {n b k j D : ℕ} {Y : Fin n → ℚ}


variable {W : ℕ}
variable {L : ℕ} {a z : Mark}

theorem indexN (e : Edge Y) (i : ℕ) : index e.val i ≤ n := by
  have h := valid_counts (Finset.mem_filter.mp e.property).2.2.2.2
  exact ((increasing _ _ h.1).2 i).trans h.2.1

theorem dataW (r : Room Y L W) (hn : 0 < n) (e : Edge Y) : Fits W (jobData hn e) := by
  have := r.big
  have := r.many
  have := r.count
  have := natH n
  have hi (i) : (index e.val i).size ≤ n :=
    (Nat.size_le_size (indexN e i)).trans (Nat.size_le.mpr Nat.lt_two_pow_self)
  have hs (i j) := (sizeAdd (index e.val i) (index e.val j)).trans
    (Nat.succ_le_succ (max_le (hi _) (hi _)))
  simp -implicitDefEqProofs only [jobData,mapW,certW,dataP,bindW,pureW,and_true]
  constructor <;> apply tabW <;> intro i <;> simp only [bindW,issueW,issue_out,Op.eval]
  · have h := (Nat.sub_le (index e.val (i.val+1)) (index e.val i.val)).trans (indexN e _)
    exact ⟨⟨(hi _).trans (by omega),(hi _).trans (by omega)⟩,divW (by grw [natH,h]; omega)⟩
  have ht := hs i.val (i.val+1)
  have hu := hs 0 1
  have ha := hi i.val
  have hb := hi (i.val+1)
  have hc := hi 0
  have hd := hi 1
  have hdif := (Nat.size_le_size (Nat.sub_le (index e.val i.val + index e.val (i.val+1))
      (index e.val 0 + index e.val 1))).trans ht
  have : Nat.size 2 = 2 := rfl
  refine ⟨⟨by omega,by omega⟩,⟨by omega,by omega⟩,⟨by omega,by omega⟩,
    ⟨by omega,by omega⟩,divW ?_⟩
  grw [castH,sizeMul]
  omega

structure SearchRoom (d : Approx.Data n) (b L W : ℕ) : Prop where
  many : 64 ≤ L
  big : 1000*L ≤ W
  space : 1000*L*L ≤ W
  count : n ≤ L
  prec : b ≤ L
  mass : ∀ i, H (d.p i) ≤ 6*L
  offset : ∀ i, H (d.c i) ≤ 6*L

theorem searchRoom (r : Room Y L W) (hn : 0 < n) (e : Edge Y) (hb : b ≤ L) :
    SearchRoom (runJobs hn Y e).data b L W := by
  have := r.many
  have := r.count
  refine ⟨r.many,r.big,r.space,r.count,hb,?_,?_⟩
  · intro i
    change H (((index e.val (i.val+1)-index e.val i.val:ℕ):ℚ)/n) ≤ _
    grw [divH,natH,natH,Nat.sub_le,indexN]
    omega
  intro i
  change H (((2*((index e.val i.val + index e.val (i.val+1)) -
    (index e.val 0 + index e.val 1)):ℕ):ℚ)/n) ≤ _
  grw [divH,natH,natH,Nat.sub_le,indexN,indexN]
  omega

variable {d : Approx.Data n}

theorem resWH (r : SearchRoom d b L W) :
    Fits W (resolution n b) ∧ H (Approx.Data.scale n b) ≤ 4*L := by
  have := r.big
  have := r.many
  have := r.count
  have := r.prec
  have := natH n
  have := mulH n n
  have : H 4096 = 13 := by norm_num [H]; rfl
  have := mulH 4096 ((n:ℚ)*n)
  have := castH (2^b)
  have := Nat.size_pow (n := b)
  have h2 : Nat.size 2 = 2 := rfl
  rw [← res_out]
  simp only [resolution,bindW,out_bind,pow_out,mul_out]
  exact ⟨⟨mulW (by omega),mulW (by omega),(powW _ _ (by rw [h2]; omega)).1,mulW (by omega)⟩,
    (mulH ..).trans (by omega)⟩

theorem widthsWH (r : SearchRoom d b L W) {x : ℚ} (hx : H x ≤ 160*L) :
    Fits W (widthsAt d b x) ∧ ∀ i, H (d.width b x i) ≤ 200*L := by
  obtain ⟨hw,hh⟩ := resWH r
  have := r.many
  have := r.big
  rw [← widthsAt_out]
  simp -implicitDefEqProofs only [widthsAt,bindW,out_bind,tab_out,res_out]
  refine ⟨⟨hw,tabW ?_⟩,?_⟩ <;> intro i <;>
    simp -implicitDefEqProofs only [bindW,mul_out,div_out,rootQ_out,add_out] <;>
    have hp := r.mass i <;> have hc := r.offset i <;>
    have ha := mulH (Approx.Data.scale n b) (d.p i) <;>
    have hb := mulH (Approx.Data.scale n b*d.p i) (Approx.Data.scale n b*d.p i) <;>
    have he := addH x (d.c i) <;>
    have hf := divH (Approx.Data.scale n b*d.p i*(Approx.Data.scale n b*d.p i)) (x+d.c i)
  · exact ⟨mulW (by omega),mulW (by omega),addW (by omega),divW (by omega),
      rootW (by omega),divW (by grw [rootH]; omega)⟩
  · grw [divH,rootH]
    omega

end Width
end LinearZero.GridPath.Meter.Serial.Code
