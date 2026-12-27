module

public import LinearZero.RampSerialRoots

/-! # Refinement of bounded unsigned operations to bit lists -/

@[expose] public section
namespace LinearZero.GridPath.Meter.Serial

inductive Op where
  | copy | add | sub | lt | mul | div | mod | gcd | sqrtDiv

def Op.eval (a b : ℕ) : Op → ℕ
  | .copy => a
  | .add => a+b
  | .sub => a-b
  | .lt => (decide (a < b)).toNat
  | .mul => a*b
  | .div => a/b
  | .mod => a%b
  | .gcd => a.gcd b
  | .sqrtDiv => (a/b).sqrt

def Op.domain (b : ℕ) : Op → Prop
  | .div | .mod | .sqrtDiv => 0 < b
  | _ => True

def Op.exec (w : ℕ) (x y : Word) : Op → Run Word
  | .copy => let r := ripple false w x [] false; ⟨r.out.1,r.units⟩
  | .add => let r := ripple false (w+1) x y false; ⟨r.out.1,r.units⟩
  | .sub => let r := ripple true w x y false; ⟨if r.out.2 then [] else r.out.1,r.units+1⟩
  | .lt => let r := ripple true w x y false; ⟨[r.out.2],r.units+1⟩
  | .mul => times w w x y
  | .div => let r := divide w w x y; ⟨r.out.1,r.units⟩
  | .mod => let r := divide w w x y; ⟨r.out.2,r.units⟩
  | .gcd => euclid w w x y
  | .sqrtDiv => ratioRoot w x y

variable {w : ℕ} {x y : Word}

theorem Op.spec (o : Op) (hw : 0 < w) (hx : val x < 2^w) (hy : val y < 2^w)
    (hd : o.domain (val y)) :
    val (o.exec w x y).out = o.eval (val x) (val y) ∧
    (o.exec w x y).units ≤ 110*w^3 := by
  have h : 1 ≤ w := hw
  have h2 := Nat.mul_le_mul_left w h
  have h3 := Nat.mul_le_mul_left (w^2) h
  have ha : 12*(w+1) ≤ 110*w^3 := by nlinarith
  have hdv : w*(12*(w+1)+6) ≤ 110*w^3 := by nlinarith
  have hu := (ripple_bound true w x y false).1
  obtain ⟨hc,hs⟩ := minus hx hy
  cases o with
  | copy =>
    have e := plus (x := x) (y := []) (k := w) (by simpa [val] using hx)
    simp only [exec,eval,e,val,(ripple_bound ..).1]
    omega
  | add =>
    have hxy : val x + val y < 2^(w+1) := by rw [pow_succ]; omega
    exact ⟨plus hxy, (ripple_bound ..).1.trans_le ha⟩
  | sub =>
    simp only [exec,eval,hu]
    cases e : (ripple true w x y false).out.2 <;> simp [e,val] at hc hs ⊢ <;> omega
  | lt =>
    have eq : (ripple true w x y false).out.2 = decide (val x < val y) := by
      apply Bool.eq_iff_iff.mpr
      simpa using hc
    simp [exec,eval,hu,val,eq]
    omega
  | mul =>
    obtain ⟨he,hcst⟩ := times_spec hx hy
    exact ⟨he,hcst.trans (by nlinarith)⟩
  | div => exact ⟨(div_mod hx hy hd).1,(div_mod hx hy hd).2.2.trans_le hdv⟩
  | mod => exact ⟨(div_mod hx hy hd).2.1,(div_mod hx hy hd).2.2.trans_le hdv⟩
  | gcd => exact gcd_spec hx hy
  | sqrtDiv =>
    obtain ⟨he,hcst⟩ := ratio_spec hx hy hd
    exact ⟨he,hcst.trans (by omega)⟩

structure Request where
  op : Op
  a : Word
  b : Word

def Request.fits (w : ℕ) (r : Request) :=
  val r.a < 2^w ∧ val r.b < 2^w ∧ r.op.domain (val r.b)

def Request.result (r : Request) := r.op.eval (val r.a) (val r.b)

/-- An arithmetic trace supplies the operands of each instruction.
This models the ALU. Producing the trace is a separate task. -/
def replay (w : ℕ) : List Request → Run (List Word)
  | [] => ⟨[],0⟩
  | r :: rs =>
    let a := r.op.exec w r.a r.b
    let t := replay w rs
    ⟨a.out :: t.out,a.units+t.units⟩

theorem replay_spec (hw : 0 < w) {l : List Request} (h : ∀ r ∈ l, r.fits w) :
    (replay w l).out.map val = l.map Request.result ∧
    (replay w l).units ≤ l.length * (110*w^3) := by
  induction l with
  | nil => simp [replay]
  | cons a l ih =>
    obtain ⟨hx,hy,hd⟩ := h a List.mem_cons_self
    obtain ⟨he,hu⟩ := a.op.spec hw hx hy hd
    obtain ⟨ht,hc⟩ := ih (fun r hr => h r (List.mem_cons_of_mem _ hr))
    simp only [replay,List.map_cons,he,ht,Request.result,List.length_cons,add_mul,one_mul]
    exact ⟨trivial,by omega⟩

end LinearZero.GridPath.Meter.Serial
