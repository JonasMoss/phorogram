module

public import LinearZero.RampSerial

/-! # Integer roots and Euclidean reduction by serial bit operations -/

@[expose] public section
namespace LinearZero.GridPath.Meter.Serial
variable {k w : ℕ} {x y : Word}

/-- Strip one pair of bits. If the shorter root is a, only 2a and
2a+1 are possible. The borrow from subtracting the odd square decides. -/
def root : ℕ → Word → Run Word
  | 0, _ => ⟨[],0⟩
  | k+1, x =>
    let p := root k x.tail.tail
    let a := true :: p.out
    let t := times (k+1) (k+1) a a
    let d := ripple true (k+1+(k+1)) x t.out false
    ⟨((!d.out.2) :: p.out),p.units+t.units+d.units+5⟩

private theorem next_root {a m n : ℕ} (lo : 4*m ≤ n) (hi : n < 4*m+4)
    (ha : a = m.sqrt) {b : Bool} (hb : b = true ↔ n < (1+2*a)*(1+2*a)) :
    (!b).toNat + 2*a = n.sqrt := by
  obtain ⟨u,v⟩ := Nat.eq_sqrt.mp ha
  apply Nat.eq_sqrt.mpr
  cases b <;> simp at hb ⊢ <;> constructor <;> nlinarith

theorem root_spec (hx : val x < 2^k * 2^k) :
    val (root k x).out = (val x).sqrt ∧ (root k x).units ≤ 60*k^3 := by
  induction k generalizing x with
  | zero => simp [root,val,show val x = 0 by simpa using hx]
  | succ k ih =>
    have h := split_val x
    have h' := split_val x.tail
    have := digit (low x)
    have h1 := digit (low x.tail)
    have lo : 4*val x.tail.tail ≤ val x := by omega
    have hi : val x < 4*val x.tail.tail+4 := by omega
    have small : val x.tail.tail < 2^k * 2^k := by rw [pow_succ] at hx; nlinarith
    obtain ⟨hp,hu⟩ := ih small
    let a := true :: (root k x.tail.tail).out
    have ha : val a < 2^(k+1) := by
      have hh := Nat.sqrt_lt.mpr small
      simp only [a,val,Bool.toNat_true,pow_succ]
      omega
    obtain ⟨ht,hv⟩ := times_spec ha ha
    have hx' : val x < 2^(k+1+(k+1)) := by rw [pow_add]; exact hx
    have ht' : val (times (k+1) (k+1) a a).out < 2^(k+1+(k+1)) := by
      rw [ht,pow_add]
      exact Nat.mul_lt_mul_of_lt_of_lt ha ha
    have hb := (minus hx' ht').1
    rw [ht] at hb
    rw [root]
    dsimp only
    refine ⟨next_root lo hi hp hb,?_⟩
    rw [(ripple_bound ..).1]
    unfold a at hv
    nlinarith [Nat.zero_le (k^2)]

/-- Division followed by integer square root, as used for width ticks. -/
def ratioRoot (w : ℕ) (x y : Word) : Run Word :=
  let q := divide w w x y
  let s := root w q.out.1
  ⟨s.out,q.units+s.units⟩

theorem ratio_spec (hx : val x < 2^w) (hy : val y < 2^w) (hp : 0 < val y) :
    val (ratioRoot w x y).out = (val x / val y).sqrt ∧
    (ratioRoot w x y).units ≤ 90*w^3 := by
  obtain ⟨hq,_,hu⟩ := div_mod hx hy hp
  have hl := (Nat.div_le_self (val x) (val y)).trans_lt hx
  rw [← hq] at hl
  obtain ⟨he,hc⟩ := root_spec (hl.trans_le (Nat.le_mul_of_pos_right _ (by positivity : 0 < 2^w)))
  simp only [ratioRoot,he,hq,hu,true_and]
  have h1 : 1 ≤ w := by by_contra! e; simp [show w = 0 by omega] at hy; omega
  nlinarith [Nat.mul_le_mul_left w h1,Nat.mul_le_mul_left (w^2) h1]

/-- A zero second register freezes the pair. Test zero by borrowing one. -/
def step (w : ℕ) (x y : Word) : Run (Word × Word) :=
  let z := ripple true (w+1) y [true] false
  if z.out.2 then ⟨(x,y),z.units+1⟩
  else
    let d := divide w w x y
    ⟨(y,d.out.2),z.units+1+d.units⟩

theorem step_spec (hx : val x < 2^w) (hy : val y < 2^w) :
    let r := step w x y
    val r.out.1 < 2^w ∧ val r.out.2 < 2^w ∧
    (val r.out.1).gcd (val r.out.2) = (val x).gcd (val y) ∧
    r.units ≤ 12*(w+1)+1+w*(12*(w+1)+6) ∧
    (if val y = 0 then val r.out.2 = 0
     else val r.out.1 = val y ∧ val r.out.2 = val x % val y) := by
  have hi : 0 < 2^w := by positivity
  have one : val [true] < 2^(w+1) := by rw [pow_succ]; simp [val]; omega
  have hc := (minus (x := y) (by rw [pow_succ]; omega) one).1
  have ht : val [true] = 1 := rfl
  rw [ht,Nat.lt_one_iff] at hc
  unfold step
  by_cases e : val y = 0
  · simp [hc,e,hx,hi,(ripple_bound ..).1]
  have hp : 0 < val y := by omega
  obtain ⟨_,hr,hu⟩ := div_mod hx hy hp
  have eq : (val y).gcd (val x % val y) = (val x).gcd (val y) := by
    rw [Nat.gcd_comm (val x),Nat.gcd_rec (val y) (val x),Nat.gcd_comm]
  simp [hc,e,(ripple_bound ..).1,hu,hr,hy,eq,(Nat.mod_lt _ hp).trans hy]

private theorem halve {m r : ℕ} (hr : 0 < r) (hm : r < m) : 2*(m%r) < m := by
  have h := Nat.mod_lt m hr
  have he := Nat.mod_add_div m r
  have hq : 1 ≤ m/r := (Nat.le_div_iff_mul_le hr).mpr (by simpa using hm.le)
  have := Nat.mul_le_mul_left r hq
  omega

def euclid (w : ℕ) : ℕ → Word → Word → Run Word
  | 0, x, _ => ⟨x,0⟩
  | k+1, x, y =>
    let a := step w x y
    let b := step w a.out.1 a.out.2
    let t := euclid w k b.out.1 b.out.2
    ⟨t.out,a.units+b.units+t.units⟩

theorem euclid_spec (hx : val x < 2^w) (hy : val y < 2^w) (hk : val y < 2^k) :
    val (euclid w k x y).out = (val x).gcd (val y) ∧
    (euclid w k x y).units ≤ 2*k*(12*(w+1)+1+w*(12*(w+1)+6)) := by
  induction k generalizing x y with
  | zero => simp [euclid,show val y = 0 by simpa using hk]
  | succ k ih =>
    obtain ⟨ha,hb,hg,hu,he⟩ := step_spec hx hy
    obtain ⟨hc,hd,hi,hv,hf⟩ := step_spec ha hb
    have hl : val (step w (step w x y).out.1 (step w x y).out.2).out.2 < 2^k := by
      split at hf
      · rw [hf]; positivity
      · rename_i hpos
        split at he
        · contradiction
        · rename_i hn
          rw [hf.2,he.1]
          have lt := (Nat.mod_lt (val x) (show 0 < val y by omega))
          rw [← he.2] at lt
          have := halve (by omega) lt
          rw [pow_succ] at hk
          omega
    obtain ⟨heq,hcst⟩ := ih hc hd hl
    simp only [euclid,heq,hi,hg,true_and]
    rw [mul_add 2 k,add_mul]
    omega

theorem gcd_spec (hx : val x < 2^w) (hy : val y < 2^w) :
    val (euclid w w x y).out = (val x).gcd (val y) ∧
    (euclid w w x y).units ≤ 110*w^3 := by
  obtain ⟨he,hu⟩ := euclid_spec hx hy hy
  refine ⟨he,hu.trans ?_⟩
  cases w with
  | zero => decide
  | succ w => ring_nf; omega

end LinearZero.GridPath.Meter.Serial
