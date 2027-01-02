module

public import LinearZero.RampCodeLoops

@[expose] public section
namespace LinearZero.GridPath.Meter.Serial.Code
attribute [local simp] Op.eval

open Scan.Q
variable {n : ℕ}

def extrema : List ℚ → P (ℚ × ℚ)
  | [] => pure (0,0)
  | [x] => pure (x,x)
  | x :: y :: l => do
    let p ← extrema (y :: l)
    return (if ← le x p.1 then x else p.1, if ← le x p.2 then p.2 else x)

def endsOf (s : Finset ℚ) : ℚ × ℚ :=
  if h : s.Nonempty then (s.min' h,s.max' h) else (0,0)

@[simp] theorem extrema_out (l : List ℚ) : out (extrema l) = endsOf l.toFinset := by
  induction l using extrema.induct with
  | case1 => simp -implicitDefEqProofs [extrema,endsOf]
  | case2 => simp -implicitDefEqProofs [extrema,endsOf]
  | case3 x y l ih =>
    have h : (y::l).toFinset.Nonempty := ⟨y,by simp⟩
    have h' := Finset.insert_nonempty x (y::l).toFinset
    simp -implicitDefEqProofs only [extrema,out_bind,out_pure,ih,le_out,decide_eq_true_eq,endsOf,
      List.toFinset_cons] at *
    simp -implicitDefEqProofs only [h,h',dite_true,Finset.min'_insert _ _ h,Finset.max'_insert _ _ h,min_def,max_def]

theorem ofFn_set (Y : Fin n → ℚ) :
    (List.ofFn Y).toFinset = Finset.univ.image Y := by ext; simp -implicitDefEqProofs [List.mem_ofFn]

def boundsP (Y : Fin n → ℚ) (a z : Mark) (k : ℕ) : P (ℚ × ℚ) := do
  let xs ← keep (fun x => do
    return (← le 0 x) && (← le x 1) && (← inside Y x k) &&
      ((!(← sameN k z.2)) || (← sameQ x z.1)) &&
      ((!(← sameN k a.2)) || (← sameN k 0) || (← sameQ x a.1)))
      (0::1::a.1::z.1::List.ofFn Y)
  extrema xs

@[simp] theorem boundsP_out (Y : Fin n → ℚ) (a z : Mark) (k : ℕ) :
    out (boundsP Y a z k) = bounds Y a z k := by
  simp -implicitDefEqProofs only [boundsP,out_bind,extrema_out,keep_out,List.toFinset_filter,
    List.toFinset_cons,ofFn_set,sameN_out,sameQ_out,out_pure,le_out,Bool.and_eq_true,inside_out,decide_eq_true_eq]
  unfold bounds choices endsOf
  simp -implicitDefEqProofs [and_assoc,or_assoc,imp_iff_not_or]

def midP (Y : Fin n → ℚ) (a z : Mark) (k : ℕ) : P Mark := do
  let t ← boundsP Y a z k
  return (← add t.1 (← mul (← sub t.2 t.1) (1/2)),k)

@[simp] theorem midP_out (Y : Fin n → ℚ) (a z : Mark) (k : ℕ) :
    out (midP Y a z k) = mid Y a z k := by simp -implicitDefEqProofs [midP,mid]

def validP (Y : Fin n → ℚ) (a z : Mark) (cs : List ℕ) : P Bool := do
  let t ← midP Y a z a.2
  let s := t :: ((← each (midP Y a z) cs) ++ [z])
  let h ← chain (fun p q => lt p.2 q.2) s
  let g ← chain (fun p q => do return (← less p.1 q.1) && (← nle p.2 q.2)) s
  let d ← every (fun p => do return (← inside Y p.1 p.2) && (← le 0 p.1) && (← le p.1 1)) s
  return (← sameMark (if ← sameN t.2 0 then (0,0) else t) a) && h && g && d

@[simp] theorem validP_out (Y : Fin n → ℚ) (a z : Mark) (cs : List ℕ) :
    out (validP Y a z cs) = true ↔ valid Y a z cs := by
  simp -implicitDefEqProofs only [validP,out_bind,sameN_out,sameMark_out,midP_out,each_out,out_pure,Bool.and_eq_true,
    decide_eq_true_eq,chain_out,lt_out,less_out,nle_out,every_out,inside_out,
    le_out,valid,and_assoc]

end LinearZero.GridPath.Meter.Serial.Code
