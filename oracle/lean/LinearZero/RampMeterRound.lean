module

public import LinearZero.RampMeterGraph

/-! # Metered adaptive rounds

A round reserves one local operation for input and spacing, one for
each probe pair, and one for returning the result. The comparison loop
is strict, so both losses of every pair are counted on a spaced sample.
-/

@[expose] public section
namespace LinearZero.GridPath.Meter
open Adaptive LossBits
variable {n b j D : ℕ} {Y : Fin n → ℚ}

private theorem sum_units {r s t k e g f B n : ℕ}
    (hr : r+1 ≤ B) (hs : s+1 ≤ B) (ht : t+1 ≤ B) (hk : k+1 ≤ B)
    (he : e+1 ≤ B) (hg : g+1 ≤ B) (hf : f+1 ≤ B) :
    1 + (batchUnits r + batchUnits s + 2*batchUnits t + (k+1) +
      batchUnits e + (e+1) + (g+1)) + 7*(n+1)*(f+1)^2 ≤ 16*(n+1)*B^2 := by
  have h1 : 1 ≤ B := by omega
  have h2 : B ≤ B^2 := le_self_pow₀ h1 (by decide)
  have h3 : B^2 ≤ (n+1)*B^2 := Nat.le_mul_of_pos_left _ (by omega)
  unfold batchUnits
  have hp := Nat.mul_le_mul_left (7*(n+1)) (Nat.pow_le_pow_left hf 2)
  nlinarith only [h1,h2,h3,hk,he,hg,hp,Nat.pow_le_pow_left hr 2,
    Nat.pow_le_pow_left hs 2,Nat.pow_le_pow_left ht 2,Nat.pow_le_pow_left he 2]

def limit (n z : ℕ) := 16*(n+1)*(11000*z^5)^2

theorem call_bound (hn : 0 < n) (hy : Query Y D) (b : ℕ) {z : ℕ} (hz : n+1 ≤ z) :
    (lossCall hn b Y).units ≤ limit n z := by
  obtain ⟨a,c,d,e,f,g,h⟩ := sizes hn hy b hz
  have hsum := sum_units (n := n) a c d e f g h
  rw [← graph_units,← prepare_units] at hsum
  have hsp : spaced Y 0 := by
    intro i
    refine ⟨(hy.inside i).1,by simpa using (hy.inside i).2,?_⟩
    intro k hk
    exact abs_pos.mpr (sub_ne_zero.mpr (fun eq => hk (hy.inj eq.symm)))
  rw [lossCall,ite_eq_left hsp]
  exact (Nat.add_le_add_left (finish_spec ..).2 _).trans hsum

def probe (hn : 0 < n) (Y : Fin n → ℚ) (j : ℕ) (u : ℚ) (i : Fin n) : Run Bool :=
  let a := lossCall hn (bits n j) (shift Y i (stepQ n j))
  let c := lossCall hn (bits n j) (shift Y i (-stepQ n j))
  ⟨compareProbe (gapDen n j) (2^bits n j) (.ofRat u) (.ofRat a.out.1) (.ofRat c.out.1),
    a.units+c.units+1⟩

def checkList (f : Fin n → Run Bool) : List (Fin n) → Run Bool
  | [] => ⟨true,1⟩
  | i :: is =>
    let a := f i
    let t := checkList f is
    ⟨a.out && t.out,a.units+t.units⟩

theorem check_spec (f : Fin n → Run Bool) (l : List (Fin n)) :
    ((checkList f l).out = true ↔ ∀ i ∈ l, (f i).out = true) ∧
    (checkList f l).units = (l.map (fun i => (f i).units)).sum + 1 := by
  induction l with
  | nil => simp [checkList]
  | cons i l ih => simp [checkList,ih.1,ih.2,add_assoc]

def attempt (hn : 0 < n) (j : ℕ) (w : Fin n → ℕ) : Run (Option (List ℕ)) :=
  let Y := centre (bits n j) w
  if spaced Y (stepQ n j) then
    let c := lossCall hn (bits n j) Y
    let t := checkList (probe hn Y j c.out.1) (List.finRange n)
    ⟨if t.out then some c.out.2 else none,1+c.units+t.units⟩
  else ⟨none,1⟩

theorem attempt_eq (hn : 0 < n) (j : ℕ) (w : Fin n → ℕ) :
    (attempt hn j w).out = GridPath.round hn j w := by
  let Y := centre (bits n j) w
  have h (u : ℚ) :
      (checkList (probe hn Y j u) (List.finRange n)).out = true ↔
      ∀ i, testAt (solver (generate hn)) Y j u i = true := by
    rw [(check_spec ..).1]
    simp only [List.mem_finRange,true_implies,probe,lossCall_eq,testAt]
  simp only [attempt,round,checkInt]
  split
  · simp only [lossCall_eq]
    split_ifs with ht hu hu
    · rfl
    · exact (hu ((h _).mp ht)).elim
    · exact (ht ((h _).mpr hu)).elim
    · rfl
  rfl

def roundLimit (n : ℕ) := n+2+(2*n+1)*limit n (n+1)

theorem attempt_bound (hn : 0 < n) (j : ℕ) (X : Fin n → ℝ) :
    (attempt hn j (digits X (bits n j))).units ≤ roundLimit n := by
  let Y := sample X j
  let U := limit n (n+1)
  unfold attempt
  dsimp only
  split
  · rename_i hs
    have hc := call_bound hn (centre_query hn hs) (bits n j) (le_refl (n+1))
    have hp (u : ℚ) (i : Fin n) : (probe hn Y j u i).units ≤ U+U+1 :=
      Nat.succ_le_succ (Nat.add_le_add
        (call_bound hn (query hn hs i (.inr (.inl rfl))) _ le_rfl)
        (call_bound hn (query hn hs i (.inr (.inr rfl))) _ le_rfl))
    have hsum (u : ℚ) (l : List (Fin n)) :
        (checkList (probe hn Y j u) l).units ≤ l.length*(U+U+1)+1 := by
      induction l with
      | nil => simp [checkList]
      | cons i l ih =>
        simp only [checkList,List.length_cons,add_mul,one_mul]
        have := hp u i
        omega
    have hl := hsum (lossCall hn (bits n j) Y).out.1 (List.finRange n)
    rw [List.length_finRange] at hl
    refine (Nat.add_le_add (Nat.add_le_add_left hc 1) hl).trans ?_
    unfold roundLimit U
    exact le_of_eq (by ring)
  · change 1 ≤ roundLimit n
    unfold roundLimit
    omega

end LinearZero.GridPath.Meter
