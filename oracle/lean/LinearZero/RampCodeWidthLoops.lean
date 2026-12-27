module

public import LinearZero.RampCodeWidthRat

@[expose] public section
namespace LinearZero.GridPath.Meter.Serial.Code
namespace Width
open Adaptive Scan.Q
variable {α β : Type} {n b k j D : ℕ} {Y : Fin n → ℚ}


variable {W : ℕ}

theorem eachW {f : α → P β} {l : List α} (h : ∀ x ∈ l, Fits W (f x)) :
    Fits W (each f l) := by
  induction l with
  | nil => exact pureW _
  | cons x l ih =>
    simp only [each,bindW,pureW,and_true]
    exact ⟨h x List.mem_cons_self,ih fun a ha => h a (List.mem_cons_of_mem _ ha)⟩

theorem keepW {f : α → P Bool} {l : List α} (h : ∀ x ∈ l, Fits W (f x)) :
    Fits W (keep f l) := by
  induction l with
  | nil => exact pureW _
  | cons x l ih =>
    simp only [keep,bindW,pureW,and_true]
    exact ⟨h x List.mem_cons_self,ih fun a ha => h a (List.mem_cons_of_mem _ ha)⟩

theorem tabW {f : Fin n → P α} (h : ∀ i, Fits W (f i)) : Fits W (tab f) := by
  have aux (l : List (α × Tape)) (hl : ∀ x ∈ l, x.2.width ≤ W+1) :
      (l.foldr (fun x t => Tape.cat x.2 t) Tape.empty).width ≤ W+1 := by
    induction l with
    | nil => exact Nat.succ_le_succ (Nat.zero_le _)
    | cons a l ih =>
      exact max_le (hl _ List.mem_cons_self) (ih (fun x hx => hl x (List.mem_cons_of_mem _ hx)))
  apply aux (List.ofFn fun i => (f i).run fast)
  intro x hx
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
  exact h i

theorem nnW (x y : ℕ) : Fits W (sameN x y) ↔ x.size ≤ W ∧ y.size ≤ W := by
  simp only [sameN,bindW,pureW,ltW]; tauto

theorem nleW (x y : ℕ) : Fits W (nle x y) ↔ x.size ≤ W ∧ y.size ≤ W := by
  simp only [nle,bindW,pureW,ltW]; tauto

theorem lengthW {l : List α} (hw : 1 ≤ W) (h : l.length.size ≤ W) : Fits W (lengthP l) := by
  induction l with
  | nil => exact pureW _
  | cons a l ih =>
    have hl := (Nat.size_le_size (Nat.le_succ l.length)).trans h
    simp only [lengthP,bindW,issueW,lengthP_out]
    exact ⟨ih hl,hl,hw⟩

end Width
end LinearZero.GridPath.Meter.Serial.Code
