module

public import LinearZero.RampMeterLocal

/-! # Serial bit arithmetic

Words are little-endian bit lists with implicit high zeros. Widths are
public loop bounds. The only data operations in the kernels are one-bit
Boolean operations, list head, tail, cons and branching on one bit.
The natural-valued interpretation is used only in specifications.
-/

@[expose] public section
namespace LinearZero.GridPath.Meter.Serial

abbrev Word := List Bool

def val : Word → ℕ
  | [] => 0
  | d :: ds => d.toNat + 2 * val ds

def low (x : Word) := x.headD false

theorem split_val (x : Word) : val x = (low x).toNat + 2 * val x.tail := by
  cases x <;> rfl

theorem digit (d : Bool) : d.toNat ≤ 1 := by cases d <;> decide

/-- Boundary encoding, outside the bit kernels. -/
def pack : ℕ → ℕ → Word
  | 0, _ => []
  | k+1, x => decide (x%2 = 1) :: pack k (x/2)

theorem val_pack {k x : ℕ} (h : x < 2^k) : val (pack k x) = x := by
  induction k generalizing x with
  | zero => simp only [pow_zero] at h; exact (Nat.eq_zero_of_le_zero (by omega : x ≤ 0)).symm
  | succ k ih =>
    rw [pow_succ] at h
    rw [pack,val,ih (by omega)]
    by_cases e : x%2 = 1 <;> simp [e] <;> omega

/-- One full adder or subtractor. In subtraction mode the flag is a borrow. -/
def cell (sub a b c : Bool) : Bool × Bool :=
  let d := a ^^ sub
  (a ^^ b ^^ c, (d && b) || ((d || b) && c))

theorem add_cell (a b c : Bool) :
    (cell false a b c).1.toNat + 2*(cell false a b c).2.toNat =
      a.toNat + b.toNat + c.toNat := by cases a <;> cases b <;> cases c <;> decide

theorem sub_cell (a b c : Bool) :
    (cell true a b c).1.toNat + b.toNat + c.toNat =
      a.toNat + 2*(cell true a b c).2.toNat := by cases a <;> cases b <;> cases c <;> decide

/-- Per column, two reads, two tails, seven Boolean gates and one cons. -/
def ripple (sub : Bool) : ℕ → Word → Word → Bool → Run (Word × Bool)
  | 0, _, _, c => ⟨([],c),0⟩
  | k+1, x, y, c =>
    let d := cell sub (low x) (low y) c
    let r := ripple sub k x.tail y.tail d.2
    ⟨(d.1 :: r.out.1,r.out.2),r.units+12⟩

variable {k w : ℕ} {x y : Word}

theorem ripple_bound (s : Bool) (k : ℕ) (x y : Word) (c : Bool) :
    let r := ripple s k x y c
    r.units = 12*k ∧ val r.out.1 < 2^k := by
  induction k generalizing x y c with
  | zero => simp [ripple,val]
  | succ k ih =>
    let d := cell s (low x) (low y) c
    obtain ⟨hu,hv⟩ := ih x.tail y.tail d.2
    simp only [ripple,val,pow_succ]
    unfold d at hu hv
    have := digit (cell s (low x) (low y) c).1
    constructor <;> omega

theorem ripple_spec (s : Bool) (hx : val x < 2^k) (hy : val y < 2^k) (c : Bool) :
    let r := (ripple s k x y c).out
    if s then val r.1 + val y + c.toNat = val x + 2^k*r.2.toNat
    else val r.1 + 2^k*r.2.toNat = val x + val y + c.toNat := by
  induction k generalizing x y c with
  | zero =>
    simp only [pow_zero] at *
    simp [ripple,val,show val x = 0 by omega,show val y = 0 by omega]
  | succ k ih =>
    rw [pow_succ] at hx hy
    have ex := split_val x
    have ey := split_val y
    have hr := ih (x := x.tail) (y := y.tail) (by omega) (by omega)
      (cell s (low x) (low y) c).2
    cases s
    · have := add_cell (low x) (low y) c
      simp only [ripple,val,pow_succ,mul_right_comm (2^k) 2, Bool.false_eq_true,ite_false] at *
      omega
    · have := sub_cell (low x) (low y) c
      simp only [ripple,val,pow_succ,mul_right_comm (2^k) 2,ite_true] at *
      omega

theorem plus (h : val x + val y < 2^k) :
    val (ripple false k x y false).out.1 = val x + val y := by
  have e := ripple_spec false (x := x) (y := y) (k := k) (by omega) (by omega) false
  cases hc : (ripple false k x y false).out.2 <;> simp [hc] at e <;> omega

theorem minus (hx : val x < 2^k) (hy : val y < 2^k) :
    let r := (ripple true k x y false).out
    (r.2 = true ↔ val x < val y) ∧ (r.2 = false → val r.1 + val y = val x) := by
  have e := ripple_spec true hx hy false
  have := (ripple_bound true k x y false).2
  cases hc : (ripple true k x y false).out.2 <;> simp [hc] at e ⊢ <;> omega

/-- Shift and add, with a full-width result. -/
def times (w : ℕ) : ℕ → Word → Word → Run Word
  | 0, _, _ => ⟨[],0⟩
  | k+1, x, y =>
    let p := times w k x.tail y
    let r := ripple false (k+1+w) (false :: p.out) (if low x then y else []) false
    ⟨r.out.1,p.units+r.units+4⟩

theorem times_spec (hx : val x < 2^k) (hy : val y < 2^w) :
    val (times w k x y).out = val x * val y ∧
    (times w k x y).units ≤ k*(12*(k+w)+4) := by
  induction k generalizing x with
  | zero => simp [times,val,show val x = 0 by simpa using hx]
  | succ k ih =>
    have bound := Nat.mul_lt_mul_of_lt_of_lt hx hy
    rw [← pow_add] at bound
    have ex := split_val x
    rw [pow_succ] at hx
    obtain ⟨he,hu⟩ := ih (x := x.tail) (by omega)
    have eq : val (false :: (times w k x.tail y).out) +
        val (if low x then y else []) = val x * val y := by
      rw [ex, val, he]
      cases low x <;> simp [val] <;> ring
    simp only [times,(ripple_bound ..).1]
    exact ⟨(plus (eq.trans_lt bound)).trans eq,by nlinarith⟩

/-- Restoring division. Append the next dividend bit to the remainder,
subtract once and inspect the borrow to choose the next quotient bit. -/
def divide (w : ℕ) : ℕ → Word → Word → Run (Word × Word)
  | 0, _, _ => ⟨([],[]),0⟩
  | k+1, x, y =>
    let p := divide w k x.tail y
    let a := low x :: p.out.2
    let r := ripple true (w+1) a y false
    let q := !r.out.2
    ⟨(q :: p.out.1,if q then r.out.1 else a),p.units+r.units+6⟩

theorem divide_spec (hx : val x < 2^k) (hy : val y < 2^w) (hp : 0 < val y) :
    let p := divide w k x y
    val p.out.1 * val y + val p.out.2 = val x ∧ val p.out.2 < val y ∧
    p.units = k*(12*(w+1)+6) := by
  induction k generalizing x with
  | zero => simp [divide,val,show val x = 0 by simpa using hx,hp]
  | succ k ih =>
    let p := divide w k x.tail y
    let a := low x :: p.out.2
    have ex := split_val x
    rw [pow_succ] at hx
    obtain ⟨he,hl,hu⟩ := ih (x := x.tail) (by omega)
    change val p.out.1 * val y + val p.out.2 = _ at he
    change val p.out.2 < _ at hl
    change p.units = _ at hu
    have ea : val a = (low x).toNat + 2 * val p.out.2 := rfl
    have := digit (low x)
    obtain ⟨hc,hs⟩ := minus (k := w+1) (x := a) (y := y)
      (by rw [pow_succ]; omega) (by rw [pow_succ]; omega)
    rw [divide]
    dsimp only
    simp only [← show p = divide w k x.tail y from rfl, ← show a = low x :: p.out.2 from rfl]
    refine ⟨?_,?_,by simp only [(ripple_bound ..).1,hu]; ring⟩
    all_goals
      cases h : (ripple true (w+1) a y false).out.2 <;>
        simp [h,val,add_mul,mul_assoc] at hc hs ⊢ <;> omega

theorem div_mod (hx : val x < 2^k) (hy : val y < 2^w) (hp : 0 < val y) :
    let p := divide w k x y
    val p.out.1 = val x / val y ∧ val p.out.2 = val x % val y ∧
    p.units = k*(12*(w+1)+6) := by
  obtain ⟨he,hl,hu⟩ := divide_spec hx hy hp
  obtain ⟨hq,hr⟩ := (Nat.div_mod_unique (a := val x) (d := val (divide w k x y).out.1) hp).mpr
    ⟨by rw [add_comm,mul_comm]; exact he,hl⟩
  exact ⟨hq.symm,hr.symm,hu⟩

end LinearZero.GridPath.Meter.Serial
