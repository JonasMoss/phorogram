module

public import LinearZero.RampSerialScan

/-! # Executable arithmetic programs with dependent instruction traces

A backend returns a numeric answer to each request. The continuation
uses that answer to construct the rest of the program. Native arithmetic
and bit-list arithmetic produce identical answers and identical traces.
-/

@[expose] public section
namespace LinearZero.GridPath.Meter.Serial.Code

structure Call where
  op : Op
  x : ℕ
  y : ℕ
  valid : op.domain y

def Call.width (c : Call) := max c.x.size c.y.size + 1
def Call.request (c : Call) : Request := ⟨c.op,pack c.x.size c.x,pack c.y.size c.y⟩
def Call.answer (c : Call) := c.op.eval c.x c.y

theorem Call.fits (c : Call) {w : ℕ} (h : c.width ≤ w) : c.request.fits w := by
  unfold width at h
  simp only [Request.fits,request,val_pack (Nat.size_le.mp (le_refl _))]
  exact ⟨Nat.size_le.mp (by omega),Nat.size_le.mp (by omega),c.valid⟩

theorem Call.result (c : Call) : c.request.result = c.answer := by
  simp only [Request.result,request,answer,val_pack (Nat.size_le.mp (le_refl _))]

structure CPU where
  run : Call → ℕ
  spec : ∀ c, run c = c.answer

def fast : CPU := ⟨Call.answer,fun _ => rfl⟩

def serial : CPU where
  run c := val (c.op.exec c.width c.request.a c.request.b).out
  spec c := by
    obtain ⟨a,b,h⟩ := c.fits (le_refl _)
    exact (c.op.spec (Nat.succ_pos _) a b h).1.trans c.result

theorem cpu_eq (u : CPU) : u = fast := by
  cases u with
  | mk f h => cases funext h; rfl

/-- Concatenation is constant time. Flatten only when exporting. -/
inductive Tape where
  | empty
  | one (c : Call)
  | cat (a b : Tape)

def Tape.list : Tape → List Call
  | .empty => []
  | .one c => [c]
  | .cat l r => l.list ++ r.list

def Tape.width : Tape → ℕ
  | .empty => 1
  | .one c => c.width
  | .cat l r => max l.width r.width

theorem Tape.bound (t : Tape) : 0 < t.width ∧ ∀ c ∈ t.list, c.width ≤ t.width := by
  induction t with
  | empty => simp [width,list]
  | one c => simp [width,list,Call.width]; omega
  | cat l r hl hr =>
    refine ⟨hl.1.trans_le (le_max_left ..),fun c h => ?_⟩
    rcases List.mem_append.mp h with h|h
    · exact (hl.2 c h).trans (le_max_left ..)
    exact (hr.2 c h).trans (le_max_right ..)

structure P (α : Type) where
  run : CPU → α × Tape

variable {α β : Type}

instance : Monad P where
  pure x := ⟨fun _ => (x,.empty)⟩
  bind a f := ⟨fun u =>
    let (x,t) := a.run u
    let (y,s) := (f x).run u
    (y,.cat t s)⟩

def out (p : P α) := (p.run fast).1
def tape (p : P α) := (p.run fast).2
def stream (p : P α) := (tape p).list.map Call.request

@[simp] theorem out_pure (a : α) : out (pure a) = a := rfl
@[simp] theorem out_bind (a : P α) (f : α → P β) :
    out (a >>= f) = out (f (out a)) := rfl
@[simp] theorem out_map (a : P α) (f : α → β) :
    out (f <$> a) = f (out a) := rfl

theorem execute (p : P α) : p.run serial = (out p,tape p) := by
  rw [cpu_eq serial]; rfl

theorem export_spec (p : P α) {w : ℕ} (hw : (tape p).width ≤ w) :
    (replay w (stream p)).out.map val = (tape p).list.map Call.answer ∧
    (replay w (stream p)).units ≤ (stream p).length * (110*w^3) := by
  obtain ⟨hp,hb⟩ := (tape p).bound
  have hf : ∀ r ∈ stream p, r.fits w := by
    intro r hr
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hr
    exact c.fits ((hb _ hc).trans hw)
  obtain ⟨he,hu⟩ := replay_spec (hp.trans_le hw) hf
  exact ⟨he.trans (by simp [stream,List.map_map,Function.comp_def,Call.result]),hu⟩

/-- Retain the computed value when a later type depends on it. -/
def certify (p : P α) {a : α} (h : out p = a) : P {x // x = a} :=
  ⟨fun u => (⟨(p.run u).1,by rw [cpu_eq u]; exact h⟩,(p.run u).2)⟩

@[simp] theorem out_certify (p : P α) {a : α} (h : out p = a) :
    out (certify p h) = ⟨a,rfl⟩ := Subtype.ext h

def issue (op : Op) (x y : ℕ) (h : op.domain y := by trivial) : P ℕ :=
  ⟨fun u => let c : Call := ⟨op,x,y,h⟩; (u.run c,.one c)⟩

@[simp] theorem issue_out (op : Op) (x y : ℕ) (h : op.domain y) :
    out (issue op x y h) = op.eval x y := rfl

def lt (a b : ℕ) : P Bool := do return (← issue .lt a b) == 1
@[simp] theorem lt_out (a b : ℕ) : out (lt a b) = decide (a < b) := by
  simp [lt,Op.eval]

def pow (a : ℕ) : ℕ → P ℕ
  | 0 => pure 1
  | k+1 => do issue .mul (← pow a k) a

@[simp] theorem pow_out (a k : ℕ) : out (pow a k) = a^k := by
  induction k <;> simp [pow, *,Op.eval,pow_succ]

end LinearZero.GridPath.Meter.Serial.Code
