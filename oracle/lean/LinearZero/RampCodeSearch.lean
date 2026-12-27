module

public import LinearZero.RampCodeLoops

@[expose] public section
namespace LinearZero.GridPath.Meter.Serial.Code
attribute [local simp] Op.eval

open Adaptive Scan.Q
variable {n t : ℕ} {Y : Fin n → ℚ}

def branch {α : Type} (c : Bool) (a b : Unit → P α) : P α :=
  if c then a () else b ()

@[simp] theorem branch_out {α : Type} (c : Bool) (a b : Unit → P α) :
    out (branch c a b) = if c then out (a ()) else out (b ()) := by cases c <;> rfl

def index (k : Key) (i : ℕ) :=
  ((k.1.2 :: k.2.2) ++ [k.2.1.2]).getD i k.2.1.2

def dataP (n : ℕ) (k : Key) : P ((Fin n → ℚ) × (Fin n → ℚ)) := do
  let f := index k
  let p ← tab (fun i : Fin n => do div (← issue .sub (f (i.val+1)) (f i.val)) n)
  let c ← tab (fun i : Fin n => do
    let u ← issue .add (f i.val) (f (i.val+1))
    let v ← issue .add (f 0) (f 1)
    div (← issue .mul 2 (← issue .sub u v)) n)
  return (p,c)

theorem dataP_out (hn : 0 < n) (e : ↥(edges Y)) :
    out (dataP n e.val) = ((runJobs hn Y e).data.p,(runJobs hn Y e).data.c) := by
  simp -implicitDefEqProofs only [dataP,out_bind,tab_out,out_pure,div_out,issue_out,Op.eval]; rfl

def makeData {d : Approx.Data n}
    (v : {z : (Fin n → ℚ) × (Fin n → ℚ) // z = (d.p,d.c)}) : Approx.Data n :=
  ⟨v.val.1,v.val.2,by rw [v.property]; exact d.mass,by rw [v.property]; exact d.offset,
    by rw [v.property]; exact d.total⟩

def jobData (hn : 0 < n) (e : ↥(edges Y)) : P (Approx.Data n) :=
  makeData (d := (runJobs hn Y e).data) <$> certify (dataP n e.val) (dataP_out hn e)

@[simp] theorem jobData_out (hn : 0 < n) (e : ↥(edges Y)) :
    out (jobData hn e) = (runJobs hn Y e).data := by
  simp -implicitDefEqProofs only [jobData,out_map,out_certify]; rfl

def resolution (n b : ℕ) : P ℚ := do
  mul (← mul 4096 (← mul n n)) (← pow 2 b)

@[simp] theorem res_out (n b : ℕ) : out (resolution n b) = Approx.Data.scale n b := by
  simp -implicitDefEqProofs [resolution,Approx.Data.scale,pow_two]

def widthsAt (d : Approx.Data n) (b : ℕ) (x : ℚ) : P (Fin n → ℚ) := do
  let h ← resolution n b
  tab fun i => do
    let y ← mul h (d.p i)
    let z ← div (← mul y y) (← add x (d.c i))
    div (← rootQ z) h

@[simp] theorem widthsAt_out (d : Approx.Data n) (b : ℕ) (x : ℚ) :
    out (widthsAt d b x) = d.width b x := by
  funext i
  simp -implicitDefEqProofs only [widthsAt,out_bind,tab_out,res_out,div_out,mul_out,rootQ_out,
    add_out,Approx.Data.width,pow_two]

def midpoint (l u : ℚ) : P ℚ := do div (← add l u) 2
@[simp] theorem midpoint_out (l u : ℚ) : out (midpoint l u) = (l+u)/2 := by simp -implicitDefEqProofs [midpoint]

def bisect (d : Approx.Data n) (b : ℕ) (L : ℚ) : ℕ → ℚ → ℚ → P ℚ
  | 0,l,u => midpoint l u
  | k+1,l,u => do
    let x ← midpoint l u
    let t ← sumQ (List.ofFn (← widthsAt d b x))
    let h ← resolution n b
    let v ← mul (← sub u l) (← pow n 3)
    let done ← le v (← div 1 h)
    let lo ← less L t
    let hi ← less (← add t (← div n h)) L
    branch done (fun _ => pure x) fun _ =>
      branch lo (fun _ => bisect d b L k x u) fun _ =>
        branch hi (fun _ => bisect d b L k l x) (fun _ => pure x)

@[simp] theorem bisect_out (d : Approx.Data n) (b : ℕ) (L : ℚ) (k : ℕ) (l u : ℚ) :
    out (bisect d b L k l u) = d.search b L k l u := by
  induction k generalizing l u with
  | zero => exact midpoint_out ..
  | succ k ih =>
    simp -implicitDefEqProofs only [bisect,out_bind,midpoint_out,sumQ_out,widthsAt_out,List.sum_ofFn,
      res_out,sub_out,mul_out,pow_out,Nat.cast_pow,le_out,less_out,add_out,div_out,
      branch_out,decide_eq_true_eq,out_pure,ih,Approx.Data.search]

def anchored (d : Approx.Data n) (b : ℕ) (L : ℚ) : P (Fin n → ℚ) := do
  let l ← div 1 (← mul n n)
  let x ← bisect d b L (Approx.Run.steps n b) l 25
  widthsAt d b x

@[simp] theorem anchored_out (d : Approx.Data n) (b : ℕ) (L : ℚ) :
    out (anchored d b L) = d.widths b L := by
  simp -implicitDefEqProofs only [anchored,out_bind,div_out,mul_out,bisect_out,widthsAt_out,Approx.Data.widths,pow_two]

end LinearZero.GridPath.Meter.Serial.Code
