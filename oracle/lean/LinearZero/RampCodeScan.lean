module

public import LinearZero.RampCodeLoops

@[expose] public section
namespace LinearZero.GridPath.Meter.Serial.Code
attribute [local simp] Op.eval

open Scan.Q
variable {n : ℕ}

def meshP (n : ℕ) : P ℚ := do
  let r ← div 1 n
  div (← mul r r) 16

@[simp] theorem meshP_out (n : ℕ) : out (meshP n) = mesh n := by
  simp -implicitDefEqProofs [meshP,mesh,pow_two]

def shareP (n i j : ℕ) : P ℚ := do sub (← div j n) (← div i n)
@[simp] theorem shareP_out (n i j : ℕ) : out (shareP n i j) = share n i j := by
  simp -implicitDefEqProofs [shareP,share]

def widthBody (t u q : ℚ) : P ℚ := do
  let r ← div q t
  let d ← sub u (← mul 2 q)
  let v ← div (← mul r r) d
  mul (← rootQ v) t

@[simp] theorem widthBody_out (t u q : ℚ) :
    out (widthBody t u q) = (Nat.sqrt ⌊(q/t)^2/(u-2*q)⌋₊ : ℚ) * t := by
  simp -implicitDefEqProofs only [widthBody,out_bind,div_out,mul_out,sub_out,rootQ_out,pow_two]

def widthP (n : ℕ) (u q : ℚ) : P ℚ := do
  let t ← div (← meshP n) (← mul 512 n)
  let a ← le 0 q
  let b ← le (← mul 2 q) u
  if a && b then widthBody t u q else pure 0

@[simp] theorem widthP_out (n : ℕ) (u q : ℚ) : out (widthP n u q) = width n u q := by
  simp -implicitDefEqProofs only [widthP,out_bind,div_out,mul_out,meshP_out,le_out,out_if,Bool.and_eq_true,
    decide_eq_true_eq,widthBody_out,out_pure,width,Scan.Q.tick]

def trial (Y : Fin n → ℚ) (j : ℕ) (R U : ℚ) (i : ℕ) : P Bool := do
  let q ← shareP n i j
  let y ← sub R (← widthP n U q)
  let d ← sub U (← mul 2 q)
  let m ← meshP n
  someAt (fun z => do
    return (← inside Y z i) && (← le z y) && (← le (← mul d (← sub y z)) m))
      (y :: List.ofFn Y)

@[simp] theorem trial_out (Y : Fin n → ℚ) (j : ℕ) (R U : ℚ) (i : ℕ) :
    out (trial Y j R U i) = true ↔ passes Y j R U i := by
  simp -implicitDefEqProofs only [trial,out_bind,shareP_out,sub_out,widthP_out,mul_out,meshP_out,someAt_out,
    out_pure,le_out,Bool.and_eq_true,inside_out,decide_eq_true_eq,passes,
    List.mem_cons,List.mem_ofFn,Finset.mem_insert,Finset.mem_image,
    Finset.mem_univ,true_and,and_assoc]

def seek (Y : Fin n → ℚ) (j : ℕ) (R U : ℚ) : ℕ → P ℕ
  | 0 => pure 0
  | k+1 => do if ← trial Y j R U (k+1) then return k+1 else seek Y j R U k

@[simp] theorem seek_out (Y : Fin n → ℚ) (j : ℕ) (R U : ℚ) (k : ℕ) :
    out (seek Y j R U k) = Nat.findGreatest (passes Y j R U) k := by
  induction k <;> simp -implicitDefEqProofs [seek, *,Nat.findGreatest_succ]

def decodeP (Y : Fin n → ℚ) : ℕ → ℕ → ℚ → ℚ → P (List ℕ)
  | 0, _, _, _ => pure []
  | k+1,j,R,U => do
    let i ← seek Y j R U (← issue .sub j 1)
    let q ← shareP n i j
    let a ← sub R (← widthP n U q)
    let b ← sub U (← mul 4 q)
    return i :: (← decodeP Y k i a b)

@[simp] theorem decodeP_out (Y : Fin n → ℚ) (k j : ℕ) (R U : ℚ) :
    out (decodeP Y k j R U) = decode Y k j R U := by
  induction k generalizing j R U <;> simp -implicitDefEqProofs [decodeP,decode,Scan.Q.pick, *]

def endList (Y : Fin n → ℚ) : P (List Mark) := do
  let a ← each (fun i => do return (Y i,← rank Y (Y i) less)) (List.finRange n)
  let b ← each (fun i => do return (Y i,← rank Y (Y i) le)) (List.finRange n)
  return (1,n) :: (a++b)

@[simp] theorem endList_out (Y : Fin n → ℚ) :
    (out (endList Y)).toFinset = ends Y := by
  simp -implicitDefEqProofs [endList,ends,List.toFinset_map]

def recordList (Y : Fin n → ℚ) (es : List Mark) : P (List (Mark × List ℕ)) := do
  let m ← div (← meshP n) 2
  let g ← issue .add (← issue .mul 864 (← pow n 2)) 1
  each (fun e : Scan.Q.Bits.Start => do
    let u ← mul e.2.1 m
    return (e.1,← decodeP Y e.2.2 e.1.2 e.1.1 u))
    (es.product ((List.range g).product (List.range (n+1))))

theorem recordList_out (Y : Fin n → ℚ) {es : List Mark} (h : es.toFinset = ends Y) :
    (out (recordList Y es)).toFinset = records Y := by
  simp -implicitDefEqProofs [recordList,List.toFinset_map,prod_set,List.toFinset_range,h,records,grid]

def sameList : List ℕ → List ℕ → P Bool
  | [],[] => pure true
  | _::_,[] | [],_::_ => pure false
  | x::xs,y::ys => do return (← sameN x y) && (← sameList xs ys)

@[simp] theorem sameList_out (l r : List ℕ) : out (sameList l r) = true ↔ l = r := by
  induction l generalizing r <;> cases r <;> simp [sameList, *]

section
variable {α : Type}

def memberP (eq : α → α → P Bool) (x : α) : List α → P Bool
  | [] => pure false
  | y::ys => do if ← eq x y then return true else memberP eq x ys

theorem memberP_out (eq : α → α → P Bool)
    (h : ∀ x y, out (eq x y) = true ↔ x = y) (x : α) (l : List α) :
    out (memberP eq x l) = true ↔ x ∈ l := by
  induction l with
  | nil => simp [memberP]
  | cons y ys ih =>
    simp only [memberP,out_bind,out_if,out_pure,h,List.mem_cons]
    split <;> simp_all

def dedupP (eq : α → α → P Bool) : List α → P (List α)
  | [] => pure []
  | x::xs => do
    let ys ← dedupP eq xs
    let found ← memberP eq x ys
    return if found then ys else x::ys

theorem dedupP_out [DecidableEq α] (eq : α → α → P Bool)
    (h : ∀ x y, out (eq x y) = true ↔ x = y) (l : List α) :
    out (dedupP eq l) = l.dedup := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [dedupP,out_bind,ih,memberP_out eq h,out_pure,List.dedup_cons']
end

def sameRecord (x y : Mark × List ℕ) : P Bool := do
  if ← sameMark x.1 y.1 then sameList x.2 y.2 else return false

theorem sameRecord_out (x y : Mark × List ℕ) : out (sameRecord x y) = true ↔ x = y := by
  cases x; cases y; simp [sameRecord]

theorem mark_eq (x y : Mark) : out (sameMark x y) = true ↔ x = y := by simp

def keyList (Y : Fin n → ℚ) : P (List Mark × List Key) := do
  let es ← dedupP sameMark (← endList Y)
  let vs := (0,0) :: (← keep (fun a => lt 0 a.2) es)
  let rs ← dedupP sameRecord (← recordList Y es)
  let ks := (vs.product rs).map (fun z => (z.1,z.2.1,z.2.2.reverse.tail))
  return (vs,ks ++ vs.map (fun v => ((0,0),v,[])))

theorem keyList_out (Y : Fin n → ℚ) :
    (out (keyList Y)).1.toFinset = vertices Y ∧ (out (keyList Y)).2.toFinset = keys Y := by
  simp -implicitDefEqProofs [keyList,List.toFinset_map,prod_set,List.toFinset_filter,dedupP_out sameMark mark_eq,
    dedupP_out sameRecord sameRecord_out,recordList_out Y (es := (out (endList Y)).dedup) (by simp),
    keys,vertices]

end LinearZero.GridPath.Meter.Serial.Code
