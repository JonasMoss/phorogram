module

public import LinearZero.RampCodeEdges
public import LinearZero.RampCodePlace
public import LinearZero.RampCodePath

@[expose] public section
namespace LinearZero.GridPath.Meter.Serial.Code
attribute [local simp] Op.eval
open Adaptive LossBits
variable {n : ℕ}

def legalP (Y : Fin n → ℚ) (D : ℕ) (a : Arc) : P Bool := do
  let h ← lt a.src.2 a.dst.2
  let k ← nle (← issue .add (← lengthP a.mid) 1) (← issue .mul 2 (← issue .sub a.dst.2 a.src.2))
  let c ← chain (fun t u => do return (← lt t.1 u.1) && (← nle t.2 u.2)) a.knots
  let g ← every (fun t => do
    let x ← div t.1 D
    return (← nle t.1 D) && (← nle t.2 n) && (← inside Y x t.2)) a.knots
  return h && k && c && g

@[simp] theorem legalP_out (Y : Fin n → ℚ) (D : ℕ) (a : Arc) :
    out (legalP Y D a) = decide (legal Y D a) := by
  apply Bool.eq_iff_iff.mpr
  simp -implicitDefEqProofs only [legalP,out_bind,out_pure,lengthP_out,issue_out,Op.eval,Bool.and_eq_true,lt_out,
    nle_out,decide_eq_true_eq,chain_out,every_out,inside_out,div_out,legal,and_assoc]

def spaceP (Y : Fin n → ℚ) (s : ℚ) : P Bool := do
  let z ← sub 1 s
  every (fun i => do
    let l ← less s (Y i)
    let r ← less (Y i) z
    let d ← every (fun k => do
      let x ← sub (Y i) (Y k)
      return (← sameN k.val i.val) || (← less s |x|)) (List.finRange n)
    return l && r && d) (List.finRange n)

@[simp] theorem spaceP_out (Y : Fin n → ℚ) (s : ℚ) :
    out (spaceP Y s) = true ↔ spaced Y s := by
  simp -implicitDefEqProofs [spaceP,spaced,Fin.val_inj,and_assoc,imp_iff_not_or,ne_eq]

def arcsP (hn : 0 < n) (b D : ℕ) (Y : Fin n → ℚ) : P (List Arc) := do
  let es ← ordered Y
  let l ← each (propose hn b D Y) es
  keep (legalP Y D) l.flatten

@[simp] theorem arcsP_out (hn : 0 < n) (b : ℕ) (Y : Fin n → ℚ) :
    out (arcsP hn b (scale b Y) Y) = arcs (generate hn) b Y := by
  simp -implicitDefEqProofs only [arcsP,out_bind,ordered_out,each_out,propose_out,keep_out,legalP_out,
    arcs,generate,List.flatMap_def]

def solveP (hn : 0 < n) (b : ℕ) (Y : Fin n → ℚ) : P (ℚ × List ℕ) := do
  let ok ← spaceP Y 0
  branch ok (fun _ => do
    let d ← scaleP b Y
    finishP n d (← arcsP hn b d Y)) (fun _ => pure (0,[]))

@[simp] theorem solveP_out (hn : 0 < n) (b : ℕ) (Y : Fin n → ℚ) :
    out (solveP hn b Y) = solver (generate hn) b Y := by
  rw [← lossCall_eq]
  simp -implicitDefEqProofs only [solveP,out_bind,branch_out,spaceP_out,scaleP_out,arcsP_out,finishP_out,
    out_pure,lossCall,prepare_eq]
  split <;> rfl

def stepP (n j : ℕ) : P ℕ := do
  issue .mul (← issue .mul 327680000 (← pow n 14)) (← pow 2 j)

@[simp] theorem stepP_out (n j : ℕ) : out (stepP n j) = stepDen n j := by
  simp -implicitDefEqProofs [stepP,stepDen]

def shiftP (Y : Fin n → ℚ) (i : Fin n) (s : ℚ) : P (Fin n → ℚ) := do
  return Function.update Y i (← add (Y i) s)

@[simp] theorem shiftP_out (Y : Fin n → ℚ) (i : Fin n) (s : ℚ) :
    out (shiftP Y i s) = shift Y i s := by simp -implicitDefEqProofs [shiftP,shift]

def checkP (hn : 0 < n) (Y : Fin n → ℚ) (j : ℕ) (u : ℚ) (i : Fin n) : P Bool := do
  let d ← stepP n j
  let s ← div 1 d
  let a ← solveP hn (bits n j) (← shiftP Y i s)
  let b ← solveP hn (bits n j) (← shiftP Y i (-s))
  let g ← issue .mul d (← issue .mul 160000 (← pow n 9))
  probeP g (← pow 2 (bits n j)) (.ofRat u) (.ofRat a.1) (.ofRat b.1)

@[simp] theorem checkP_out (hn : 0 < n) (Y : Fin n → ℚ) (j : ℕ) (u : ℚ) (i : Fin n) :
    out (checkP hn Y j u i) = testAt (solver (generate hn)) Y j u i := by
  simp -implicitDefEqProofs only [checkP,out_bind,stepP_out,div_out,shiftP_out,solveP_out,issue_out,Op.eval,
    pow_out,probeP_out,testAt,gapDen,stepQ]

def centerP (b : ℕ) (w : Fin n → ℕ) : P (Fin n → ℚ) := do
  let d ← pow 2 b
  tab (fun i => div (w i) d)

@[simp] theorem centerP_out (b : ℕ) (w : Fin n → ℕ) :
    out (centerP b w) = centre b w := by
  simp -implicitDefEqProofs [centerP]; rfl

/-- A strict round from prefixes. Only the spacing rejection bypasses
the center and the full sequence of positive and negative shifts. -/
def program (hn : 0 < n) (j : ℕ) (w : Fin n → ℕ) : P (Option (List ℕ)) := do
  let Y ← centerP (bits n j) w
  let d ← stepP n j
  let ok ← spaceP Y (← div 1 d)
  branch ok (fun _ => do
    let c ← solveP hn (bits n j) Y
    let yes ← every (checkP hn Y j c.1) (List.finRange n)
    return if yes then some c.2 else none) (fun _ => pure none)

@[simp] theorem program_out (hn : 0 < n) (j : ℕ) (w : Fin n → ℕ) :
    out (program hn j w) = GridPath.round hn j w := by
  simp -implicitDefEqProofs only [program,out_bind,centerP_out,stepP_out,div_out,branch_out,spaceP_out,
    solveP_out,out_pure,every_out,List.mem_finRange,true_implies,checkP_out,
    GridPath.round,checkInt,stepQ]
  rfl

theorem serial_round (hn : 0 < n) (j : ℕ) (w : Fin n → ℕ) :
    (program hn j w).run serial = (GridPath.round hn j w,tape (program hn j w)) := by
  rw [execute,program_out]

end LinearZero.GridPath.Meter.Serial.Code
