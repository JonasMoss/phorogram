module

public import LinearZero.RampCodeSearch
public import LinearZero.RampCodeBounds

@[expose] public section
namespace LinearZero.GridPath.Meter.Serial.Code
attribute [local simp] Op.eval
open Adaptive Scan.Q
variable {n : ℕ} {Y : Fin n → ℚ}

def lcmP (Y : Fin n → ℚ) : List (Fin n) → P ℕ
  | [] => pure 1
  | i :: is => do
    let a := (Y i).den
    let b ← lcmP Y is
    quotient (← issue .mul a b) (← issue .gcd a b)

@[simp] theorem lcmP_out (Y : Fin n → ℚ) (l : List (Fin n)) :
    out (lcmP Y l) = l.toFinset.lcm (fun i => (Y i).den) := by
  induction l with
  | nil => simp -implicitDefEqProofs [lcmP]
  | cons x xs ih =>
    simp -implicitDefEqProofs only [lcmP,out_bind,issue_out,Op.eval,quotient_out,ih,List.toFinset_cons,Finset.lcm_insert]
    rfl

def scaleP (b : ℕ) (Y : Fin n → ℚ) : P ℕ := do
  issue .mul (← pow 2 (11+Nat.log 2 n+b)) (← lcmP Y (List.finRange n))

@[simp] theorem scaleP_out (b : ℕ) (Y : Fin n → ℚ) : out (scaleP b Y) = scale b Y := by
  simp -implicitDefEqProofs [scaleP,scale,Scan.Q.Bits.common]

def tickP (D : ℕ) (x : ℚ) : P ℕ := do floorQ (← mul x D)

@[simp] theorem tickP_out (D : ℕ) (x : ℚ) : out (tickP D x) = GridPath.tick D x := by
  simp -implicitDefEqProofs [tickP,GridPath.tick]

def projectP (Y : Fin n → ℚ) (D : ℕ) (a z : Mark) (k : ℕ) (x : ℚ) : P ℕ := do
  let p ← boundsP Y a z k
  let m := if ← le p.2 x then p.2 else x
  tickP D (if ← le p.1 m then m else p.1)

@[simp] theorem projectP_out (Y : Fin n → ℚ) (D : ℕ) (a z : Mark) (k : ℕ) (x : ℚ) :
    out (projectP Y D a z k x) = project Y D a z k x := by
  simp -implicitDefEqProofs only [projectP,out_bind,le_out,decide_eq_true_eq,tickP_out,boundsP_out,project,min_def,max_def]

def cutP (Y : Fin n → ℚ) (D : ℕ) (k : Key) (ws : List ℚ) (i j : ℕ) : P ℕ := do
  projectP Y D k.1 k.2.1 j (← sub k.2.1.1 (← sumQ (ws.drop i)))

@[simp] theorem cutP_out (Y : Fin n → ℚ) (D : ℕ) (k : Key) (ws : List ℚ) (i j : ℕ) :
    out (cutP Y D k ws i j) = project Y D k.1 k.2.1 j (k.2.1.1 - (ws.drop i).sum) := by
  simp -implicitDefEqProofs [cutP]

def placeP (D : ℕ) (Y : Fin n → ℚ) (k : Key) (left : Option ℚ) (w : Fin n → ℚ) : P Arc := do
  let cut := cutP Y D k (List.ofFn w)
  let mid ← each (fun p => do return (← cut (p.2+1) p.1,p.1)) k.2.2.zipIdx
  let u ← match left with
    | some x => tickP D x
    | none => do
      let q ← cut 0 0
      pure (if ← nle 1 q then q else 1)
  let extra := if (← sameN k.1.2 0) && (← lt 0 u) then [(u,0)] else []
  return ⟨(← tickP D k.1.1,k.1.2),extra ++ mid,(← tickP D k.2.1.1,k.2.1.2)⟩

@[simp] theorem placeP_out (b : ℕ) (Y : Fin n → ℚ) (k : Key) (left : Option ℚ) (w : Fin n → ℚ) :
    out (placeP (scale b Y) Y k left w) = place b Y k left w := by
  cases left <;>
    simp -implicitDefEqProofs only [placeP,place,out_bind,out_pure,each_out,cutP_out,nle_out,decide_eq_true_eq,
      sameN_out,Bool.and_eq_true,lt_out,tickP_out,max_def,List.mapIdx_eq_zipIdx_map]

def firstP (Y : Fin n → ℚ) : P ℚ := do return (← extrema (List.ofFn Y)).1

theorem firstP_out (hn : 0 < n) (Y : Fin n → ℚ) : out (firstP Y) = first hn Y := by
  have h : (Finset.univ.image Y).Nonempty := ⟨_,Finset.mem_image_of_mem Y (Finset.mem_univ ⟨0,hn⟩)⟩
  simp -implicitDefEqProofs [firstP,ofFn_set,endsOf,h,first]

def propose (hn : 0 < n) (b D : ℕ) (Y : Fin n → ℚ) (e : ↥(edges Y)) : P (List Arc) := do
  let k := e.val
  let a := k.1
  let z := k.2.1
  let d ← jobData hn e
  let l ← sub z.1 a.1
  let fixed ← placeP D Y k (some a.1) (← anchored d b l)
  if ← sameN a.2 0 then
    let x ← firstP Y
    let h ← le 0 x
    let g ← less x z.1
    let u ← le z.1 1
    let l' ← branch (h && g && u) (fun _ => sub z.1 x) (fun _ => pure l)
    let pinned ← placeP D Y k (some x) (← anchored d b l')
    let free ← placeP D Y k none (← widthsAt d b (← mul 2 (d.p ⟨0,hn⟩)))
    return if (← less 0 x) && g then [fixed,pinned,free] else [fixed,free]
  else return [fixed]

theorem alt_eq (hn : 0 < n) (e : ↥(edges Y)) :
    let x := first hn Y
    let z := e.val.2.1.1
    (secondJobs hn Y e).data = (runJobs hn Y e).data ∧
    (secondJobs hn Y e).len =
      if 0 ≤ x ∧ x < z ∧ z ≤ 1 then z-x else e.val.2.1.1-e.val.1.1 := by
  intro x z
  simp -implicitDefEqProofs only [secondJobs,x,z]
  split <;> simp_all; rfl

@[simp] theorem propose_out (hn : 0 < n) (b : ℕ) (e : ↥(edges Y)) :
    out (propose hn b (scale b Y) Y e) = proposals hn b Y e := by
  simp -implicitDefEqProofs only [propose,out_bind,sameN_out,out_pure,out_if,jobData_out,placeP_out,anchored_out,sub_out,
    firstP_out hn,le_out,less_out,mul_out,widthsAt_out,branch_out,Bool.and_eq_true,
    decide_eq_true_eq,and_assoc,proposals,(alt_eq hn e).1,(alt_eq hn e).2]
  rfl

end LinearZero.GridPath.Meter.Serial.Code
