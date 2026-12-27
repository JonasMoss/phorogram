module

public import LinearZero.RampCodeScan
public import LinearZero.RampCodeBounds

@[expose] public section
namespace LinearZero.GridPath.Meter.Serial.Code
open Scan.Q
variable {n : ℕ} {Y : Fin n → ℚ}

def memMark (a : Mark) (l : List Mark) := someAt (sameMark a) l

@[simp] theorem memMark_out (a : Mark) (l : List Mark) :
    out (memMark a l) = true ↔ a ∈ l := by simp [memMark]

def sameList : List ℕ → List ℕ → P Bool
  | [],[] => pure true
  | _::_,[] | [],_::_ => pure false
  | x::xs,y::ys => do return (← sameN x y) && (← sameList xs ys)

@[simp] theorem sameList_out (l r : List ℕ) : out (sameList l r) = true ↔ l = r := by
  induction l generalizing r <;> cases r <;> simp [sameList, *]

def sameKey (x y : Key) : P Bool := do
  return (← sameMark x.1 y.1) && (← sameMark x.2.1 y.2.1) && (← sameList x.2.2 y.2.2)

@[simp] theorem sameKey_out (x y : Key) : out (sameKey x y) = true ↔ x = y := by
  rcases x with ⟨a,b,c⟩
  rcases y with ⟨d,e,f⟩
  simp [sameKey,and_assoc]

def unique : List Key → P (List Key)
  | [] => pure []
  | x::l => do
    let ys ← unique l
    let found ← someAt (sameKey x) ys
    return if found then ys else x::ys

@[simp] theorem unique_out (l : List Key) : out (unique l) = l.dedup := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    have h : out (someAt (sameKey x) l.dedup) = true ↔ x ∈ l.dedup := by
      simp [someAt_out]
    simp only [unique,out_bind,out_pure,ih,h,List.dedup_cons']
    split_ifs <;> rfl

def edgeKeys (Y : Fin n → ℚ) : P (List Key) := do
  let (vs,ks) ← keyList Y
  keep (fun z => do
    let h ← lt z.1.2 z.2.1.2
    let g ← validP Y z.1 z.2.1 z.2.2
    return (← memMark z.1 vs) && (← memMark z.2.1 vs) && h && g) (← unique ks)

theorem edgeKeys_out (Y : Fin n → ℚ) :
    (out (edgeKeys Y)).toFinset = edges Y := by
  obtain ⟨hv,hk⟩ := keyList_out Y
  simp -implicitDefEqProofs only [edgeKeys,out_bind,unique_out,memMark_out,keep_out,out_pure,List.toFinset_filter,List.toFinset_dedup,
    hk,edges,lt_out,Bool.and_eq_true,decide_eq_true_eq,validP_out,and_assoc,← hv,
    List.mem_toFinset]

theorem edgeKeys_nodup (Y : Fin n → ℚ) : (out (edgeKeys Y)).Nodup := by
  simp only [edgeKeys,out_bind,unique_out,keep_out]
  exact (List.nodup_dedup _).filter _

def lexCounts : List ℕ → List ℕ → P Bool
  | [],_ => pure true
  | _::_,[] => pure false
  | a::l,b::r => do
    let c ← lt a b
    let d ← lexCounts l r
    return c || ((← sameN a b) && d)

@[simp] theorem lexCounts_out (l r : List ℕ) : out (lexCounts l r) = true ↔ l ≤ r := by
  induction l generalizing r <;> cases r <;>
    simp -implicitDefEqProofs [lexCounts, *]
  · exact le_of_lt List.Lex.nil
  · rw [le_iff_lt_or_eq (a := _::_),List.cons_lt_cons_iff,List.cons.injEq,le_iff_lt_or_eq (α := List ℕ)]
    tauto

def keyLE (x y : Key) : P Bool := do
  let a ← less x.1.1 y.1.1
  let b ← lt x.1.2 y.1.2
  let c ← less x.2.1.1 y.2.1.1
  let d ← lt x.2.1.2 y.2.1.2
  let e ← lexCounts x.2.2 y.2.2
  return a || ((← sameQ x.1.1 y.1.1) && (b || ((← sameN x.1.2 y.1.2) && (c ||
    ((← sameQ x.2.1.1 y.2.1.1) && (d || ((← sameN x.2.1.2 y.2.1.2) && e)))))))

@[simp] theorem keyLE_out (x y : Key) : out (keyLE x y) = true ↔ keyOrder x ≤ keyOrder y := by
  simp -implicitDefEqProofs [keyLE,keyOrder,Prod.Lex.toLex_le_toLex]

abbrev Edge (Y : Fin n → ℚ) := ↥(edges Y)

def insertP (x : Edge Y) : List (Edge Y) → P (List (Edge Y))
  | [] => pure [x]
  | y::l => do
    if ← keyLE x.val y.val then return x::y::l
    else return y :: (← insertP x l)

def sortP : List (Edge Y) → P (List (Edge Y))
  | [] => pure []
  | x::xs => do insertP x (← sortP xs)

section
attribute [local instance] edgeOrder
local instance (priority := high) keyOrd : LE (Edge Y) := (edgeOrder Y).toLE
theorem insertP_out (x : Edge Y) (l : List (Edge Y)) :
    out (insertP x l) = List.orderedInsert (· ≤ ·) x l := by
  induction l with
  | nil => simp [insertP]
  | cons y l ih =>
    have e : out (keyLE x.val y.val) = true ↔ x ≤ y := keyLE_out x.val y.val
    simp -implicitDefEqProofs only [insertP,out_bind,out_if,out_pure,e,ih,List.orderedInsert_cons]

theorem sortP_out (l : List (Edge Y)) :
    out (sortP l) = List.insertionSort (· ≤ ·) l := by
  induction l <;> simp -implicitDefEqProofs [sortP,insertP_out, *]

def typed (l : List Key) (h : l.toFinset = edges Y) : List (Edge Y) :=
  l.attach.map fun k => ⟨k.val,by rw [← h,List.mem_toFinset]; exact k.property⟩

theorem sorted (l : List Key) (h : l.toFinset = edges Y) (hl : l.Nodup) :
    out (sortP (typed l h)) = edgeList Y := by
  have ht : (typed l h).map Subtype.val = l := by
    simp -implicitDefEqProofs [typed,List.map_map,Function.comp_def]
    exact List.attach_map_subtype_val _
  have nd : (typed l h).Nodup := List.Nodup.of_map _ (by rw [ht]; exact hl)
  have he : (typed l h).toFinset = (edges Y).attach := by
    ext k
    simp -implicitDefEqProofs only [List.mem_toFinset,Finset.mem_attach,iff_true]
    have hm : k.val ∈ (typed l h).map Subtype.val := by
      rw [ht,← List.mem_toFinset,h]
      exact k.property
    obtain ⟨a,ha,he⟩ := List.mem_map.mp hm
    exact (Subtype.ext he : a = k) ▸ ha
  rw [sortP_out]
  let := edgeOrder Y
  let r := (· ≤ · : Edge Y → Edge Y → Prop)
  have hp := List.perm_insertionSort r (typed l h)
  have eq := (List.toFinset_sort r (hp.nodup_iff.mpr nd)).mpr (List.pairwise_insertionSort r _)
  have heq : (List.insertionSort r (typed l h)).toFinset = (typed l h).toFinset := by
    ext; simp only [List.mem_toFinset,hp.mem_iff]
  rw [heq,he] at eq
  exact eq.symm

end

def ordered (Y : Fin n → ℚ) : P (List (Edge Y)) := do
  let l ← certify (edgeKeys Y) rfl
  sortP (typed l.val (by rw [l.property]; exact edgeKeys_out Y))

@[simp] theorem ordered_out (Y : Fin n → ℚ) : out (ordered Y) = edgeList Y := by
  simp -implicitDefEqProofs only [ordered,out_bind,out_certify]
  exact sorted _ _ (edgeKeys_nodup Y)

end LinearZero.GridPath.Meter.Serial.Code
