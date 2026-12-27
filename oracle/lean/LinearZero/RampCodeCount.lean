module

public import LinearZero.RampCodeCost

@[expose] public section
namespace LinearZero.GridPath.Meter.Serial.Code
namespace Count
open Adaptive Scan.Q
variable {α β : Type} {n b k j D : ℕ} {Y : Fin n → ℚ}


def N (p : P α) := (tape p).count

@[simp] theorem bindN (x : P α) (f : α → P β) :
    N (x >>= f) = N x + N (f (out x)) := rfl
@[simp] theorem pureN (x : α) : N (pure x) = 0 := rfl
@[simp] theorem mapN (x : P α) (f : α → β) : N (f <$> x) = N x := Nat.add_zero _
@[simp] theorem certN (p : P α) {a : α} (h : out p = a) : N (certify p h) = N p := rfl
@[simp] theorem ifN (p : Prop) [Decidable p] (x y : P α) :
    N (if p then x else y) = if p then N x else N y := by split <;> rfl
@[simp] theorem issueN (o : Op) (a b : ℕ) (h : o.domain b) : N (issue o a b h) = 1 := rfl

theorem tabN (f : Fin n → P α) (h : ∀ i, N (f i) ≤ k) : N (tab f) ≤ n*k := by
  have aux (l : List (α × Tape)) (hl : ∀ x ∈ l, x.2.count ≤ k) :
      (l.foldr (fun x t => Tape.cat x.2 t) Tape.empty).count ≤ l.length*k := by
    induction l with
    | nil => simp [Tape.count]
    | cons a l ih =>
      rw [List.foldr_cons,Tape.count,List.length_cons,add_mul,one_mul,add_comm _ k]
      exact Nat.add_le_add (hl a List.mem_cons_self) (ih (fun x hx => hl x (by simp [hx])))
  apply (aux (List.ofFn fun i => (f i).run fast) ?_).trans_eq (by simp)
  intro x hx
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
  exact h i

theorem eachN {f : α → P β} {l : List α} (h : ∀ i ∈ l, N (f i) ≤ k) :
    N (each f l) ≤ l.length*k := by
  induction l with
  | nil => simp [each]
  | cons a l ih =>
    simp only [each,bindN,pureN,add_zero,List.length_cons,add_mul,one_mul]
    rw [add_comm _ k]
    exact Nat.add_le_add (h a List.mem_cons_self) (ih (fun x hx => h x (by simp [hx])))

theorem keepN {f : α → P Bool} {l : List α} (h : ∀ i ∈ l, N (f i) ≤ k) :
    N (keep f l) ≤ l.length*k := by
  induction l with
  | nil => simp [keep]
  | cons a l ih =>
    simp only [keep,bindN,pureN,add_zero,List.length_cons,add_mul,one_mul]
    rw [add_comm _ k]
    exact Nat.add_le_add (h a List.mem_cons_self) (ih (fun x hx => h x (by simp [hx])))

theorem chainN {f : α → α → P Bool} {l : List α} (h : ∀ i j, N (f i j) ≤ k) :
    N (chain f l) ≤ l.length*k := by
  induction l using chain.induct with
  | case1 a b t ih =>
    simp only [chain,bindN,pureN,add_zero,List.length_cons,add_mul,one_mul] at *
    have := h a b
    omega
  | case2 => simp [chain]

theorem branchN {c : Bool} {a b : Unit → P α} (ha : N (a ()) ≤ k) (hb : N (b ()) ≤ k) :
    N (branch c a b) ≤ k := by cases c <;> assumption

theorem powN (a k : ℕ) : N (pow a k) = k := by induction k <;> simp [pow, *]

theorem quotientN (a b : ℕ) : N (quotient a b) ≤ 2 := by
  simp -implicitDefEqProofs only [quotient,bindN,certN,lt,issueN,pureN,out_certify]
  split
  · exact Nat.le_refl 2
  · exact Nat.le_succ 1

theorem reducedN (a : ℤ) (b : ℕ) : N (reduced a b) ≤ 6 := by
  simp -implicitDefEqProofs only [reduced,bindN,lt,issueN,ifN,pureN]
  split
  · decide
  · grw [quotientN,quotientN]

theorem normN (a : ℤ) (b : ℕ) : N (norm a b) ≤ 6 := by
  simp only [norm,mapN,certN]; exact reducedN ..

theorem fracN (a b : ℤ) : N (frac a b) ≤ 6 := by unfold frac; split <;> apply normN

theorem ltN (a b : ℕ) : N (lt a b) = 1 := rfl
theorem diffN (a b : ℕ) : N (diff a b) = 2 := by simp -implicitDefEqProofs [diff,ltN]
theorem iaddN (a b : ℤ) : N (iadd a b) = 4 := by simp only [iadd,bindN,issueN,diffN]
theorem imulN (a b : ℤ) : N (imul a b) = 1 := rfl
theorem iltN (a b : ℤ) : N (ilt a b) = 3 := rfl
theorem lessN (a b : ℚ) : N (less a b) = 5 := rfl
theorem leN (a b : ℚ) : N (le a b) = 5 := rfl
theorem addN (a b : ℚ) : N (add a b) ≤ 13 := by
  simp -implicitDefEqProofs only [add,bindN,imulN,iaddN,issueN]; grw [normN]
theorem subN (a b : ℚ) : N (sub a b) ≤ 13 := addN ..
theorem mulN (a b : ℚ) : N (mul a b) ≤ 8 := by
  simp -implicitDefEqProofs only [mul,bindN,imulN,issueN]; grw [normN]
theorem divN (a b : ℚ) : N (div a b) ≤ 8 := by
  simp -implicitDefEqProofs only [div,bindN,imulN]; grw [fracN]

end Count
end LinearZero.GridPath.Meter.Serial.Code
