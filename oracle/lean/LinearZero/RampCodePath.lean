module

public import LinearZero.RampCodeLoops

@[expose] public section
namespace LinearZero.GridPath.Meter.Serial.Code
attribute [local simp] Op.eval

open LossBits

def combine (a b : Cost) : P Cost := do
  let x ← imul a.num b.den
  let y ← imul b.num a.den
  return ⟨← iadd x y,← issue .mul a.den b.den⟩

@[simp] theorem combine_out (a b : Cost) : out (combine a b) = a.add b := by
  simp -implicitDefEqProofs [combine,Cost.add,Cost.cross]

def cheaper (a b : Cost) : P Bool := do
  return !(← ilt (← imul b.num a.den) (← imul a.num b.den))

@[simp] theorem cheaper_out (a b : Cost) : out (cheaper a b) = a.le b := by
  apply Bool.eq_iff_iff.mpr
  simp -implicitDefEqProofs [cheaper,Cost.le,Cost.cross]
  exact (decide_eq_true_iff).symm

def termP (n D : ℕ) (a b : Tick) : P Cost := do
  let d ← issue .sub b.1 a.1
  let k ← issue .sub b.2 a.2
  let p ← issue .mul (← pow k 2) (← pow D 2)
  let s ← issue .mul (← issue .mul 2 k) n
  let q ← issue .mul (← issue .mul s d) (← issue .add a.1 b.1)
  let r ← issue .mul (← issue .mul (← pow n 2) D) d
  return ⟨← diff p q,r⟩

@[simp] theorem termP_out (n D : ℕ) (a b : Tick) : out (termP n D a b) = term n D a b := by
  simp -implicitDefEqProofs only [termP,term,out_bind,out_pure,issue_out,Op.eval,diff_out,pow_out]

def loss (n D : ℕ) : List Tick → P Cost
  | a :: b :: t => do
    let p ← loss n D (b :: t)
    if ← lt a.2 b.2 then combine (← termP n D a b) p else return p
  | _ => pure Cost.zero

@[simp] theorem loss_out (n D : ℕ) (l : List Tick) : out (loss n D l) = eval n D l := by
  induction l using loss.induct with
  | case1 => simp -implicitDefEqProofs [loss,eval, *]
  | case2 l h =>
    match l with
    | [] => rfl
    | [_] => rfl
    | x::y::t => exact (h x y t rfl).elim

def sameTick (x y : Tick) : P Bool := do return (← sameN x.1 y.1) && (← sameN x.2 y.2)

@[simp] theorem sameTick_out (x y : Tick) : out (sameTick x y) = decide (x = y) := by
  apply Bool.eq_iff_iff.mpr; cases x; cases y; simp -implicitDefEqProofs [sameTick]

def best (n D : ℕ) (v : Tick) : List Row → P (Option Row)
  | [] => pure none
  | r :: rs => do
    let p ← best n D v rs
    if ← sameTick r.last v then
      match p with
      | none => return some r
      | some s =>
        let h ← cheaper (← loss n D r.knots) (← loss n D s.knots)
        return if h then some r else some s
    else return p

@[simp] theorem best_out (n D : ℕ) (v : Tick) (rs : List Row) :
    out (best n D v rs) = pick n D v rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp -implicitDefEqProofs only [best,out_bind,sameTick_out,decide_eq_true_eq,ih,out_if,out_pure,pick]
    cases pick n D v rs <;> simp -implicitDefEqProofs [cost]; rfl

def layersP (n D : ℕ) (E : List Arc) : ℕ → P (List Row)
  | 0 => pure [start]
  | k+1 => do
    let rs ← layersP n D E k
    let l ← each (fun a => do return (← best n D a.src rs).map (fun r => push r a)) E
    return start :: l.filterMap id

@[simp] theorem layersP_out (n D : ℕ) (E : List Arc) (k : ℕ) :
    out (layersP n D E k) = table n D E k := by
  induction k <;> simp -implicitDefEqProofs [layersP,table, *,List.filterMap_map]; rfl

def countsP : List ℕ → P (List ℕ)
  | i::j::t => do
    let c ← countsP (j::t)
    if ← lt i j then return (← issue .sub j i) :: c else return c
  | _ => pure []

@[simp] theorem countsP_out (l : List ℕ) : out (countsP l) = counts l := by
  induction l using countsP.induct with
  | case1 => simp -implicitDefEqProofs [countsP,counts, *]
  | case2 l h =>
    match l with
    | [] => rfl
    | [_] => rfl
    | x::y::t => exact (h x y t rfl).elim

def finishP (n D : ℕ) (E : List Arc) : P (ℚ × List ℕ) := do
  let rs ← layersP n D E n
  match ← best n D (D,n) rs with
  | none => return (0,[])
  | some r =>
    let c ← loss n D r.knots
    return (← norm c.num c.den,← countsP (r.knots.map Prod.snd))

theorem finishP_out (n D : ℕ) (E : List Arc) :
    out (finishP n D E) = (finish n D E).out := by
  rw [(finish_spec ..).1]
  simp -implicitDefEqProofs only [finishP,out_bind,layersP_out,best_out,solve]
  cases pick n D (D,n) (table n D E n) <;>
    simp -implicitDefEqProofs [answer,cost,Cost.rat,Rat.divInt_ofNat]

def probeP (G T : ℕ) (c p m : Cost) : P Bool := do
  let l ← combine ⟨← imul 2 c.num,c.den⟩ ⟨2,T⟩
  let r ← combine (← combine p m) ⟨8,G⟩
  return !(← cheaper r l)

@[simp] theorem probeP_out (G T : ℕ) (c p m : Cost) :
    out (probeP G T c p m) = compareProbe G T c p m := by
  simp -implicitDefEqProofs [probeP,compareProbe,left,right,twice]

end LinearZero.GridPath.Meter.Serial.Code
