module

public import LinearZero.RampCodeRat

@[expose] public section
namespace LinearZero.GridPath.Meter.Serial.Code
attribute [local simp] Op.eval

variable {α β : Type} {n : ℕ}

@[simp] theorem out_if (p : Prop) [Decidable p] (x y : P α) :
    out (if p then x else y) = if p then out x else out y := by split <;> rfl

def each (f : α → P β) : List α → P (List β)
  | [] => pure []
  | x :: xs => do return (← f x) :: (← each f xs)

@[simp] theorem each_out (f : α → P β) (l : List α) :
    out (each f l) = l.map (fun x => out (f x)) := by
  induction l <;> simp [each, *]

def keep (f : α → P Bool) : List α → P (List α)
  | [] => pure []
  | x :: xs => do
    let a ← f x
    let ys ← keep f xs
    return if a then x :: ys else ys

@[simp] theorem keep_out (f : α → P Bool) (l : List α) :
    out (keep f l) = l.filter (fun x => out (f x)) := by
  induction l <;> simp [keep, *,List.filter_cons]

def every (f : α → P Bool) (l : List α) : P Bool := do
  return (← each f l).all id

@[simp] theorem every_out (f : α → P Bool) (l : List α) :
    out (every f l) = true ↔ ∀ x ∈ l, out (f x) = true := by
  simp [every,List.all_eq_true]

def someAt (f : α → P Bool) (l : List α) : P Bool := do
  return (← each f l).any id

@[simp] theorem someAt_out (f : α → P Bool) (l : List α) :
    out (someAt f l) = true ↔ ∃ x ∈ l, out (f x) = true := by
  simp [someAt,List.any_eq_true]

def chain (f : α → α → P Bool) : List α → P Bool
  | x :: y :: l => do return (← f x y) && (← chain f (y::l))
  | _ => pure true

@[simp] theorem chain_out (f : α → α → P Bool) (l : List α) :
    out (chain f l) = true ↔ l.IsChain (fun x y => out (f x y) = true) := by
  induction l using chain.induct <;> simp [chain, *,List.isChain_cons_cons]
  rename_i t h
  match t with
  | [] => simp
  | [_] => simp
  | a::b::l => exact (h a b l rfl).elim

def tab (f : Fin n → P α) : P (Fin n → α) :=
  ⟨fun u =>
    let xs := List.ofFn fun i => (f i).run u
    (fun i => (xs[i.val]'(by simp [xs])).1,
      xs.foldr (fun x t => .cat x.2 t) .empty)⟩

@[simp] theorem tab_out (f : Fin n → P α) :
    out (tab f) = fun i => out (f i) := by
  funext i
  simp [out,tab]

def sumQ : List ℚ → P ℚ
  | [] => pure 0
  | x :: xs => do add x (← sumQ xs)

@[simp] theorem sumQ_out (l : List ℚ) : out (sumQ l) = l.sum := by
  induction l <;> simp [sumQ, *]

def lengthP : List α → P ℕ
  | [] => pure 0
  | _ :: l => do issue .add (← lengthP l) 1

@[simp] theorem lengthP_out (l : List α) : out (lengthP l) = l.length := by
  induction l <;> simp [lengthP, *]

def sameN (x y : ℕ) : P Bool := do return !((← lt x y) || (← lt y x))
def sameQ (x y : ℚ) : P Bool := do return !((← less x y) || (← less y x))

@[simp] theorem sameN_out (x y : ℕ) : out (sameN x y) = decide (x = y) := by
  apply Bool.eq_iff_iff.mpr
  simp [sameN]; omega

@[simp] theorem sameQ_out (x y : ℚ) : out (sameQ x y) = decide (x = y) := by
  apply Bool.eq_iff_iff.mpr
  simp [sameQ]; constructor
  · intro h; exact le_antisymm h.2 h.1
  · rintro rfl; simp

def sameMark (x y : Scan.Q.Mark) : P Bool := do
  return (← sameQ x.1 y.1) && (← sameN x.2 y.2)

@[simp] theorem sameMark_out (x y : Scan.Q.Mark) :
    out (sameMark x y) = decide (x = y) := by
  apply Bool.eq_iff_iff.mpr; cases x; cases y; simp [sameMark]

def rank (Y : Fin n → ℚ) (q : ℚ) (cmp : ℚ → ℚ → P Bool) : P ℕ := do
  let l ← keep (fun i => cmp (Y i) q) (List.finRange n)
  lengthP l

theorem rank_eq (Y : Fin n → ℚ) (q : ℚ) (cmp : ℚ → ℚ → P Bool) :
    out (rank Y q cmp) =
      (Finset.univ.filter fun i => out (cmp (Y i) q) = true).card := by
  have h : (List.finRange n).toFinset = Finset.univ := by ext; simp
  have hd := (List.nodup_finRange n).filter (fun i => out (cmp (Y i) q))
  simp only [rank,out_bind,keep_out,lengthP_out,← List.toFinset_card_of_nodup hd,
    List.toFinset_filter,h]

@[simp] theorem below_out (Y : Fin n → ℚ) (q : ℚ) :
    out (rank Y q less) = Scan.Q.below Y q := by simp [rank_eq,Scan.Q.below]
@[simp] theorem upto_out (Y : Fin n → ℚ) (q : ℚ) :
    out (rank Y q le) = Scan.Q.upto Y q := by simp [rank_eq,Scan.Q.upto]

def nle (a b : ℕ) : P Bool := do return !(← lt b a)
@[simp] theorem nle_out (a b : ℕ) : out (nle a b) = decide (a ≤ b) := by
  apply Bool.eq_iff_iff.mpr; simp [nle]

def inside (Y : Fin n → ℚ) (q : ℚ) (i : ℕ) : P Bool := do
  return (← nle (← rank Y q less) i) && (← nle i (← rank Y q le))

@[simp] theorem inside_out (Y : Fin n → ℚ) (q : ℚ) (i : ℕ) :
    out (inside Y q i) = true ↔ Scan.Q.below Y q ≤ i ∧ i ≤ Scan.Q.upto Y q := by
  simp [inside]


theorem prod_set [DecidableEq α] [DecidableEq β] (a : List α) (b : List β) :
    (a.product b).toFinset = a.toFinset ×ˢ b.toFinset := by ext ⟨x,y⟩; simp

theorem fin_set (n : ℕ) : (List.finRange n).toFinset = Finset.univ := by ext; simp

end LinearZero.GridPath.Meter.Serial.Code
