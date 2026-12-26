module

public import LinearZero.RampBoxEnds

/-!
# A padded cone model for a count list

Reserve slot `k` for the bin starting at count `k`. Unused slots have
share and width one and an offset of minus one, so they cost zero and
place no constraints on the coordinates. Filling a slot removes its
offset and adds the affine part of the bin loss.
-/

noncomputable section
@[expose] public section
namespace LinearZero.Cone.Graph.Run
open FreeCuts Rigid Set

variable {n : ℕ} {X : Fin n → ℝ} {a b : Knot} {k l : ℕ}

abbrev Table (n : ℕ) := Model (Fin (n+1)) (Fin (n+1))

def share (n k l : ℕ) := (l:ℝ)/n - (k:ℝ)/n

def coeff (X : Fin n → ℝ) (a b : Knot) (k : ℕ) (i : Fin (n+1)) :=
  if i = slot n k then sSup (locus X a b k) - sInf (locus X a b k) else 0

theorem point_aff (X : Fin n → ℝ) (a b : Knot) (x : Fin (n+1) → ℝ) (k : ℕ) :
    aff (sInf (locus X a b k)) (coeff X a b k) x = (point X a b x k).1 := by
  simp [aff,coeff,ite_mul,point]

def blank (n : ℕ) : Table n :=
  ⟨fun _ => 1,fun _ => 1,fun _ _ => 0,-((n+1:ℕ):ℝ),fun _ => 0⟩

def fill (X : Fin n → ℝ) (a b : Knot) (k l : ℕ) (M : Table n) : Table n :=
  let p := share n k l
  let u := sInf (locus X a b k)
  let v := sInf (locus X a b l)
  let r := coeff X a b k
  let s := coeff X a b l
  { p := fun i => if i = slot n k then p else M.p i
    b := fun i => if i = slot n k then v - u else M.b i
    c := fun i => if i = slot n k then s - r else M.c i
    d := M.d + 1 - 2*p*(u+v)
    e := fun i => M.e i - 2*p*(r i+s i) }

def build (X : Fin n → ℝ) (a b : Knot) : List ℕ → Table n
  | k :: l :: s => fill X a b k l (build X a b (l :: s))
  | _ => blank n

def model (X : Fin n → ℝ) (a b : Knot) (cs : List ℕ) : Table n :=
  build X a b (a.2 :: (cs ++ [b.2]))

variable {M : Table n} {x : Fin (n+1) → ℝ} {i : Fin (n+1)}

theorem width_self (X : Fin n → ℝ) (a b : Knot) (k l : ℕ) (M : Table n)
    (x : Fin (n+1) → ℝ) :
    (fill X a b k l M).width x (slot n k) = (point X a b x l).1 - (point X a b x k).1 := by
  rw [← point_aff,← point_aff]
  simp only [Model.width,fill,ite_true,aff,Pi.sub_apply,sub_mul,Finset.sum_sub_distrib]
  ring

theorem width_other (X : Fin n → ℝ) (a b : Knot) (k l : ℕ) (M : Table n)
    (x : Fin (n+1) → ℝ) (hi : i ≠ slot n k) :
    (fill X a b k l M).width x i = M.width x i := by
  simp [Model.width,fill,hi]

theorem fill_fits (h : M.width x (slot n k) = 1) :
    (fill X a b k l M).Fits x ↔
    (point X a b x k).1 < (point X a b x l).1 ∧ M.Fits x := by
  constructor
  · intro hf
    have hw := hf.2 (slot n k)
    rw [width_self] at hw
    refine ⟨sub_pos.mp hw,hf.1,fun j => ?_⟩
    by_cases he : j = slot n k
    · rw [he,h]; exact one_pos
    · rw [← width_other X a b k l M x he]
      exact hf.2 j
  · rintro ⟨lt,hf⟩
    refine ⟨hf.1,fun j => ?_⟩
    by_cases he : j = slot n k
    · rw [he,width_self]
      exact sub_pos.mpr lt
    · rw [width_other _ _ _ _ _ _ _ he]
      exact hf.2 j

private theorem fill_linear (X : Fin n → ℝ) (a b : Knot) (k l : ℕ) (M : Table n)
    (x : Fin (n+1) → ℝ) :
    aff (fill X a b k l M).d (fill X a b k l M).e x =
      aff M.d M.e x + 1 - 2*share n k l*((point X a b x k).1 + (point X a b x l).1) := by
  rw [← point_aff,← point_aff]
  simp only [fill,aff,sub_mul,mul_assoc,add_mul,Finset.sum_sub_distrib,← Finset.mul_sum,
    Finset.sum_add_distrib]
  ring

private theorem fill_reciprocal (hp : M.p (slot n k) = 1) (hw : M.width x (slot n k) = 1) :
    (∑ i, ((fill X a b k l M).p i)^2 / (fill X a b k l M).width x i) =
      (∑ i, (M.p i)^2 / M.width x i) +
      ((share n k l)^2 / ((point X a b x l).1 - (point X a b x k).1) - 1) := by
  let z := (share n k l)^2 / ((point X a b x l).1 - (point X a b x k).1) - 1
  have eq : z = ∑ i, if i = slot n k then z else 0 := by simp
  change _ = _ + z
  rw [eq,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases he : i = slot n k
  · rw [he,width_self,hp,hw]
    simp only [fill,ite_true,z]
    ring
  · rw [width_other _ _ _ _ _ _ _ he]
    simp [fill,he]

theorem fill_cost (hn : 0 < n) (hp : M.p (slot n k) = 1) (hw : M.width x (slot n k) = 1)
    (h₀ : 0 ≤ (point X a b x k).1) (hlt : (point X a b x k).1 < (point X a b x l).1)
    (h₁ : (point X a b x l).1 ≤ 1) :
    (fill X a b k l M).cost x = binLoss ramp n (point X a b x k) (point X a b x l) + M.cost x := by
  unfold Model.cost
  rw [fill_linear,fill_reciprocal hp hw,bin_formula hn h₀ hlt h₁]
  change _ = ((share n k l)^2 / ((point X a b x l).1 - (point X a b x k).1) -
    2 * share n k l * ((point X a b x k).1 + (point X a b x l).1)) + _
  ring

variable {s : List ℕ}

private theorem unused (X : Fin n → ℝ) (a b : Knot) (x : Fin (n+1) → ℝ)
    (hc : (k :: s).IsChain (· < ·)) (hb : ∀ j ∈ k :: s, j ≤ n) (hi : i.val < k) :
    (build X a b (k :: s)).p i = 1 ∧ (build X a b (k :: s)).width x i = 1 := by
  induction s generalizing k with
  | nil => simp [build,blank, Model.width,aff]
  | cons l s ih =>
    obtain ⟨kl,h⟩ := List.isChain_cons_cons.mp hc
    have he : i ≠ slot n k := fun e => hi.ne ((congrArg Fin.val e).trans (slot_val (hb _ (by simp))))
    have h' := ih h (fun j hj => hb j (List.mem_cons_of_mem _ hj)) (hi.trans kl)
    rw [build,width_other _ _ _ _ _ _ _ he]
    simpa [fill,he] using h'

theorem build_positive (hn : 0 < n) (X : Fin n → ℝ) (a b : Knot)
    (hc : s.IsChain (· < ·)) (i : Fin (n+1)) :
    0 < (build X a b s).p i := by
  induction s with
  | nil => simp [build,blank]
  | cons k s ih =>
    cases s with
    | nil => simp [build,blank]
    | cons l s =>
      obtain ⟨kl,h⟩ := List.isChain_cons_cons.mp hc
      rw [build]
      simp only [fill]
      split
      · exact sub_pos.mpr (div_lt_div_of_pos_right (Nat.cast_lt.mpr kl) (by positivity))
      · exact ih h

theorem build_fits (hc : s.IsChain (· < ·)) (hb : ∀ j ∈ s, j ≤ n) :
    (build X a b s).Fits x ↔ x ∈ box _ ∧
      (s.map (point X a b x)).IsChain (fun p q => p.1 < q.1) := by
  induction s with
  | nil => simp [build,blank,Model.Fits,Model.width,aff]
  | cons k s ih =>
    cases s with
    | nil => simp [build,blank,Model.Fits,Model.width,aff]
    | cons l s =>
      obtain ⟨kl,h⟩ := List.isChain_cons_cons.mp hc
      have hb' (j) (hj : j ∈ l :: s) := hb j (List.mem_cons_of_mem _ hj)
      have hi : (slot n k).val < l := (slot_val (hb _ (by simp))).trans_lt kl
      have hw := (unused X a b x h hb' hi).2
      rw [build, fill_fits hw, ih h hb']
      simp only [List.map_cons,List.isChain_cons_cons]
      exact and_left_comm

theorem build_cost (hn : 0 < n) (hc : s.IsChain (· < ·)) (hb : ∀ j ∈ s, j ≤ n)
    (hl : (s.map (point X a b x)).IsChain (fun p q => p.1 < q.1))
    (hm : ∀ j ∈ s, (point X a b x j).1 ∈ Icc (0:ℝ) 1) :
    (build X a b s).cost x = loss ramp n (s.map (point X a b x)) := by
  induction s with
  | nil => simp [build,blank,Model.cost,Model.width,aff,loss]
  | cons k s ih =>
    cases s with
    | nil => simp [build,blank,Model.cost,Model.width,aff,loss]
    | cons l s =>
      obtain ⟨kl,h⟩ := List.isChain_cons_cons.mp hc
      have hb' (j) (hj : j ∈ l :: s) := hb j (List.mem_cons_of_mem _ hj)
      have hi : (slot n k).val < l := (slot_val (hb _ (by simp))).trans_lt kl
      obtain ⟨hp,hw⟩ := unused X a b x h hb' hi
      rw [List.map_cons,List.map_cons,List.isChain_cons_cons] at hl
      rw [build,fill_cost hn hp hw (hm k (by simp)).1 hl.1 (hm l (by simp)).2,
        ih h hb' (by simpa using hl.2) (fun j hj => hm j (List.mem_cons_of_mem _ hj))]
      rfl

end LinearZero.Cone.Graph.Run
