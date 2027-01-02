module

public import LinearZero.RampCoverage

/-!
# Costed list implementation of the ramp path search

Units here are local operations on one row or one arc. These include
evaluation and comparison of two row losses, and copying an entire row.
Their bit price is supplied separately. Empty calls cost one unit.
-/

@[expose] public section
namespace LinearZero.GridPath.Meter
open LossBits

structure Run (α : Type) where
  out : α
  units : ℕ

variable {n D : ℕ}

def choose (n D : ℕ) (v : Tick) : List Row → Run (Option Row)
  | [] => ⟨none,1⟩
  | r :: rs =>
    let p := choose n D v rs
    if r.last = v then
      match p.out with
      | none => ⟨some r,p.units+1⟩
      | some s =>
        let best := if (cost n D r).le (cost n D s) then r else s
        ⟨some best,p.units+2⟩
    else ⟨p.out,p.units+1⟩

theorem choose_spec (n D : ℕ) (v : Tick) (rs : List Row) :
    (choose n D v rs).out = pick n D v rs ∧
    (choose n D v rs).units ≤ 2*rs.length+1 := by
  induction rs with
  | nil => exact ⟨rfl,le_rfl⟩
  | cons r rs ih =>
    simp only [choose,pick,← ih.1,List.length_cons]
    split
    · cases (choose n D v rs).out <;> simp only
      · exact ⟨trivial,by omega⟩
      split <;> exact ⟨rfl,by omega⟩
    exact ⟨rfl,by dsimp; omega⟩

def layer (n D : ℕ) (rs : List Row) : List Arc → Run (List Row)
  | [] => ⟨[],1⟩
  | a :: es =>
    let p := choose n D a.src rs
    let t := layer n D rs es
    match p.out with
    | none => ⟨t.out,p.units+t.units+1⟩
    | some r => ⟨push r a :: t.out,p.units+t.units+2⟩

theorem layer_spec (n D : ℕ) (rs : List Row) (E : List Arc) :
    (layer n D rs E).out = E.filterMap (extend n D rs) ∧
    (layer n D rs E).units ≤ E.length*(2*rs.length+3)+1 := by
  induction E with
  | nil => simp [layer]
  | cons a es ih =>
    obtain ⟨eq,le⟩ := choose_spec n D a.src rs
    simp only [layer,List.filterMap_cons,extend,← eq,← ih.1,List.length_cons,add_mul,one_mul]
    cases (choose n D a.src rs).out <;> exact ⟨rfl,by dsimp; omega⟩

def layers (n D : ℕ) (E : List Arc) : ℕ → Run (List Row)
  | 0 => ⟨[start],1⟩
  | k+1 =>
    let prev := layers n D E k
    let t := layer n D prev.out E
    ⟨start :: t.out,prev.units+t.units+1⟩

theorem layers_spec (n D : ℕ) (E : List Arc) (k : ℕ) :
    (layers n D E k).out = table n D E k ∧
    (layers n D E k).units ≤ k*(E.length*(2*E.length+5)+2)+1 := by
  induction k with
  | zero => simp [layers,table]
  | succ k ih =>
    simp only [layers,table,ih.1]
    obtain ⟨eq,le⟩ := layer_spec n D (table n D E k) E
    have m := Nat.mul_le_mul_left E.length
      (show 2*(table n D E k).length+3 ≤ 2*E.length+5 by
        have := size n D E k; omega)
    rw [add_mul,one_mul]
    exact ⟨by rw [eq],by omega⟩

def finish (n D : ℕ) (E : List Arc) : Run (ℚ × List ℕ) :=
  let rs := layers n D E n
  let p := choose n D (D,n) rs.out
  let result := match p.out with
    | some r => answer n D r
    | none => (0,[])
  ⟨result,rs.units+p.units+1⟩

theorem finish_spec (n D : ℕ) (E : List Arc) :
    (finish n D E).out = (match solve n D E with
      | some r => answer n D r
      | none => (0,[])) ∧
    (finish n D E).units ≤ 7*(n+1)*(E.length+1)^2 := by
  obtain ⟨eq,le⟩ := layers_spec n D E n
  obtain ⟨eq',le'⟩ := choose_spec n D (D,n) (table n D E n)
  simp only [finish,solve,eq,eq']
  refine ⟨trivial,?_⟩
  have := size n D E n
  nlinarith [Nat.zero_le (n*E.length^2),Nat.zero_le (n*E.length)]

end LinearZero.GridPath.Meter
