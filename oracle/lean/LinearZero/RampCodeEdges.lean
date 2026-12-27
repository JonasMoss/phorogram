module

public import LinearZero.RampCodeScan
public import LinearZero.RampCodeBounds

@[expose] public section
namespace LinearZero.GridPath.Meter.Serial.Code
open Scan.Q
variable {n : ℕ} {Y : Fin n → ℚ}

def edgeKeys (Y : Fin n → ℚ) : P (List Key) := do
  let (vs,ks) ← keyList Y
  keep (fun z => do
    let h ← lt z.1.2 z.2.1.2
    let g ← validP Y z.1 z.2.1 z.2.2
    return decide (z.1 ∈ vs) && decide (z.2.1 ∈ vs) && h && g) ks.dedup

theorem edgeKeys_out (Y : Fin n → ℚ) :
    (out (edgeKeys Y)).toFinset = edges Y := by
  obtain ⟨hv,hk⟩ := keyList_out Y
  simp -implicitDefEqProofs only [edgeKeys,out_bind,keep_out,out_pure,List.toFinset_filter,List.toFinset_dedup,
    hk,edges,lt_out,Bool.and_eq_true,decide_eq_true_eq,validP_out,and_assoc,← hv,
    List.mem_toFinset]

def lexCounts : List ℕ → List ℕ → P Bool
  | [],_ => pure true
  | _::_,[] => pure false
  | a::l,b::r => do
    let c ← lt a b
    let d ← lexCounts l r
    return c || (decide (a = b) && d)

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
  return a || (x.1.1 == y.1.1 && (b || (x.1.2 == y.1.2 && (c ||
    (x.2.1.1 == y.2.1.1 && (d || (x.2.1.2 == y.2.1.2 && e)))))))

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
  l.dedup.attach.map fun k => ⟨k.val,by rw [← h,List.mem_toFinset]; simpa using k.property⟩

theorem sorted (l : List Key) (h : l.toFinset = edges Y) :
    out (sortP (typed l h)) = edgeList Y := by
  have ht : (typed l h).map Subtype.val = l.dedup := by
    simp -implicitDefEqProofs [typed,List.map_map,Function.comp_def]
    exact List.attach_map_subtype_val _
  have nd : (typed l h).Nodup := List.Nodup.of_map _ (by rw [ht]; exact List.nodup_dedup _)
  have he : (typed l h).toFinset = (edges Y).attach := by
    ext k
    simp -implicitDefEqProofs only [List.mem_toFinset,Finset.mem_attach,iff_true]
    have hm : k.val ∈ (typed l h).map Subtype.val := by
      rw [ht,List.mem_dedup,← List.mem_toFinset,h]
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
  simp -implicitDefEqProofs only [ordered,out_bind,out_certify,sorted]

end LinearZero.GridPath.Meter.Serial.Code
