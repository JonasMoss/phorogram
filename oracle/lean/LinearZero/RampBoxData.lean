module

public import LinearZero.RampBoxRat
public import LinearZero.RampBoxQ

/-!
# Rational data for a single run

The interval bounds and the five arrays of local cone coefficients can
be computed over the rationals. Their real casts agree exactly with the
model used for the cone reduction.
-/

@[expose] public section
namespace LinearZero.Scan.Q
open Cone.Graph

variable {n : ℕ}

abbrev Mark := ℚ × ℕ

def choices (X : Fin n → ℚ) (a b : Mark) (k : ℕ) : Finset ℚ :=
  (insert 0 (insert 1 (insert a.1 (insert b.1 (Finset.univ.image X))))).filter fun z =>
    (0 ≤ z ∧ z ≤ 1) ∧ (below X z ≤ k ∧ k ≤ upto X z) ∧
    (k = b.2 → z = b.1) ∧ (k = a.2 → k ≠ 0 → z = a.1)

def bounds (X : Fin n → ℚ) (a b : Mark) (k : ℕ) : ℚ × ℚ :=
  let s := choices X a b k
  if h : s.Nonempty then (s.min' h,s.max' h) else (0,0)

def mid (X : Fin n → ℚ) (a b : Mark) (k : ℕ) : Mark :=
  let t := bounds X a b k
  (t.1 + (t.2 - t.1) * (1/2), k)

structure Data (n : ℕ) where
  p : Fin (n+1) → ℚ
  b : Fin (n+1) → ℚ
  c : Fin (n+1) → Fin (n+1) → ℚ
  d : ℚ
  e : Fin (n+1) → ℚ

def coeff (X : Fin n → ℚ) (a b : Mark) (k : ℕ) (i : Fin (n+1)) :=
  if i = Run.slot n k then (bounds X a b k).2 - (bounds X a b k).1 else 0

def blank (n : ℕ) : Data n :=
  ⟨fun _ => 1,fun _ => 1,fun _ _ => 0,-((n+1:ℕ):ℚ),fun _ => 0⟩

def fill (X : Fin n → ℚ) (a b : Mark) (k l : ℕ) (M : Data n) : Data n :=
  let p := share n k l
  let u := (bounds X a b k).1
  let v := (bounds X a b l).1
  let r := coeff X a b k
  let s := coeff X a b l
  { p := fun i => if i = Run.slot n k then p else M.p i
    b := fun i => if i = Run.slot n k then v - u else M.b i
    c := fun i => if i = Run.slot n k then s - r else M.c i
    d := M.d + 1 - 2*p*(u+v)
    e := fun i => M.e i - 2*p*(r i+s i) }

def build (X : Fin n → ℚ) (a b : Mark) : List ℕ → Data n
  | k :: l :: s => fill X a b k l (build X a b (l :: s))
  | _ => blank n

def model (X : Fin n → ℚ) (a b : Mark) (cs : List ℕ) : Data n :=
  build X a b (a.2 :: (cs ++ [b.2]))

noncomputable section
open FreeCuts Rigid

variable (X : Fin n → ℚ) (a b : Mark) (k : ℕ)

theorem choices_real :
    Run.choices (real X) (knot a) (knot b) k = (choices X a b k).image (fun q : ℚ => (q:ℝ)) := by
  classical
  have hs : insert (0:ℝ) (insert 1 (insert (knot a).1 (insert (knot b).1
      (Finset.univ.image (real X))))) =
      (insert 0 (insert 1 (insert a.1 (insert b.1 (Finset.univ.image X))))).image
        (fun q : ℚ => (q:ℝ)) := by
    simp [Finset.image_insert,Finset.image_image,Function.comp_def,knot]
    rfl
  unfold Run.choices choices
  rw [hs,Finset.filter_image]
  congr 1
  apply Finset.filter_congr
  intro q _
  simp [Run.locus,allowed,knot]
  norm_cast
  simp

theorem bounds_real :
    ((bounds X a b k).1:ℝ) = sInf (Run.locus (real X) (knot a) (knot b) k) ∧
    ((bounds X a b k).2:ℝ) = sSup (Run.locus (real X) (knot a) (knot b) k) := by
  have h := Run.extrema (real X) (knot a) (knot b) k
  dsimp only at h
  rw [choices_real] at h
  unfold bounds
  dsimp only
  split
  · rename_i hn
    rw [dite_eq_left (hn.image (fun q : ℚ => (q:ℝ))),Finset.min'_image Rat.cast_mono,Finset.max'_image Rat.cast_mono] at h
    exact (Prod.mk.inj h.symm)
  · rename_i hn
    rw [dite_eq_right (mt (Finset.image_nonempty (f := fun q : ℚ => (q:ℝ))).mp hn)] at h
    simpa using (Prod.mk.inj h.symm)

theorem mid_real :
    knot (mid X a b k) = Run.mid (real X) (knot a) (knot b) k := by
  simp only [mid,knot,Rat.cast_add,Rat.cast_mul,Rat.cast_sub,Rat.cast_div,Rat.cast_one,
    Rat.cast_ofNat,(bounds_real X a b k).1,(bounds_real X a b k).2]
  rfl

def Data.real (M : Data n) : Run.Table n :=
  ⟨fun i => M.p i,fun i => M.b i,fun i j => M.c i j,M.d,fun i => M.e i⟩

theorem coeff_real (i : Fin (n+1)) :
    (coeff X a b k i : ℝ) = Run.coeff (real X) (knot a) (knot b) k i := by
  unfold coeff Run.coeff Run.slot
  split <;> simp [(bounds_real X a b k).1,(bounds_real X a b k).2]

theorem fill_real (l : ℕ) (M : Data n) :
    (fill X a b k l M).real = Run.fill (real X) (knot a) (knot b) k l M.real := by
  simp only [Data.real,fill,Run.fill,apply_ite,Rat.cast_sub,Rat.cast_add,
    Rat.cast_mul,Rat.cast_one,Rat.cast_ofNat,share_real,coeff_real,
    (bounds_real X a b k).1,(bounds_real X a b l).1]
  congr 1
  funext i j
  simp only [ite_apply,apply_ite (Rat.cast : ℚ → ℝ),Pi.sub_apply,Rat.cast_sub,coeff_real]

theorem model_real (cs : List ℕ) :
    (model X a b cs).real = Run.model (real X) (knot a) (knot b) cs := by
  have h : (blank n).real = Run.blank n := by simp [blank,Data.real,Run.blank]
  suffices ∀ s, (build X a b s).real = Run.build (real X) (knot a) (knot b) s from this _
  intro s
  induction s with
  | nil => simpa [build,Run.build] using h
  | cons j s ih =>
    cases s with
    | nil => simpa [build,Run.build] using h
    | cons l s => rw [build,Run.build,fill_real,ih]

end
end LinearZero.Scan.Q
