module
public import HistogramAIC.LikelihoodSegment
import Mathlib.Tactic

/-! Splitting a histogram at fixed block boundaries.
See oracle/notes/likelihood-count.md, "Concentration on the price mesh in Lean". -/
open Set
noncomputable section
@[expose] public section
namespace OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment

variable {n m K k : ℕ} {X : Sample n} {F : ℝ → ℝ → ℝ} {C s l u t r : ℝ}

-- Only the very first bin of a remaining suffix can have doubled occupancy.
private def front (X : Sample n) (K : ℕ) (a l r : ℝ) :=
  cap X (2*K) l r ∧ (a < l → cap X K l r)

private theorem twice (h : cap X K l r) : cap X (2*K) l r := by
  unfold cap at *
  omega

private theorem strip_front {a : ℝ} (p : Seg X (front X K a) F l r k s) (ha : a < l) :
    Seg X (cap X K) F l r k s := by
  induction p with
  | single e h => exact .single e (h.2 ha)
  | cons e h c _ ih => exact .cons e (h.2 ha) c (ih (ha.trans e.lt))

private theorem widen {a b : ℝ} (e : Bin X l r) (ha : a ≤ l) (hb : r ≤ b) :
    Bin X a b := by
  obtain ⟨i,hi⟩ := e.occ
  exact ⟨e.width.trans (sub_le_sub hb ha), i, ha.trans_lt hi.1, hi.2.trans hb⟩

private theorem combine (a : l ≤ u) (b : u ≤ r) (h : cap X K l u) (g : cap X K u r) :
    cap X (2*K) l r := by
  unfold cap at *
  rw [count_add X a b]
  omega

private theorem widen_first (p : Seg X (cap X K) F u r k s)
    (ht : t ≤ u) (h : cap X K t u)
    (hF : ∀ {a b}, Bin X a b → cap X (2*K) a b → |F a b| ≤ C) :
    ∃ z, Seg X (front X K t) F t r k z ∧ s ≤ z + 2*C := by
  cases p with
  | single e g =>
    have f := widen e ht le_rfl
    have j := combine ht e.lt.le h g
    refine ⟨_,.single f ⟨j,fun x => (lt_irrefl _ x).elim⟩,?_⟩
    linarith only [(abs_le.mp (hF e (twice g))).2, (abs_le.mp (hF f j)).1]
  | cons e g c q =>
    have f := widen e ht le_rfl
    have j := combine ht e.lt.le h g
    refine ⟨_,.cons f ⟨j,fun x => (lt_irrefl _ x).elim⟩ c
      (q.mono fun _ _ d => ⟨twice d,fun _ => d⟩),?_⟩
    linarith only [(abs_le.mp (hF e (twice g))).2, (abs_le.mp (hF f j)).1]

-- Carry the bin immediately before the next candidate crossing. At the crossing,
-- absorb the two fragments into the neighbouring full bins, even at an exact cut.
private theorem split_aux (e : Bin X l u) (h : cap X K l u) (cu : ∃ i, X i = u)
    (p : Seg X (cap X K) F u r k s) (hu : u ≤ t) (hr : t < r)
    (hm : 2*K < binCount X t r)
    (hF : ∀ {a b}, Bin X a b → cap X (2*K) a b → |F a b| ≤ C) :
    ∃ a b y z, Seg X (cap X (2*K)) F l t a y ∧ Seg X (front X K t) F t r b z ∧
      a+b=k ∧ F l u+s ≤ y+z+5*C := by
  induction p generalizing l with
  | single f g =>
    have := count_add X hu hr.le
    unfold cap at g
    omega
  | @cons u v r k s f g cv tail ih =>
    by_cases hv : t ≤ v
    · have add := count_add X hu hv
      have gl : cap X K u t := by unfold cap at g ⊢; omega
      have gr : cap X K t v := by unfold cap at g ⊢; omega
      obtain ⟨z,q,hz⟩ := widen_first tail hv gr hF
      have d := widen e le_rfl hu
      have j := combine e.lt.le hu h gl
      refine ⟨_,_,_,_,.single d j,q,by omega,?_⟩
      linarith only [hz,(abs_le.mp (hF e (twice h))).2,(abs_le.mp (hF f (twice g))).2,
        (abs_le.mp (hF d j)).1]
    · obtain ⟨a,b,y,z,q,w,hk,hs⟩ := ih f g cv (le_of_not_ge hv) hr hm
      exact ⟨_,_,_,_,.cons e (twice h) cu q,w,by omega,by linarith only [hs]⟩

-- Leave the potentially enlarged first bin untouched. The mass on the left
-- forces even the second bin to end before the proposed boundary.
private theorem split_one (p : Seg X (front X K l) F l r k s) (hl : l < t) (hr : t < r)
    (ml : 6*K < binCount X l t) (mr : 2*K < binCount X t r)
    (hF : ∀ {a b}, Bin X a b → cap X (2*K) a b → |F a b| ≤ C) :
    ∃ a b y z, Seg X (cap X (2*K)) F l t a y ∧ Seg X (front X K t) F t r b z ∧
      a+b+1=k ∧ s ≤ y+z+5*C := by
  cases p with
  | single e h =>
    have := count_add X hl.le hr.le
    have g := h.1
    unfold cap at g
    omega
  | @cons _ u _ _ _ e h cu q =>
    have g := h.1
    cases strip_front q e.lt with
    | single f j =>
      have := count_add X hl.le hr.le
      have := count_add X e.lt.le f.lt.le
      unfold cap at g j
      omega
    | @cons _ v _ _ _ f j cv tail =>
      have hv : v ≤ t := by
        by_contra! htv
        have := count_add X e.lt.le f.lt.le
        have := count_add X hl.le htv.le
        unfold cap at g j
        omega
      obtain ⟨a,b,y,z,d,w,hk,hs⟩ := split_aux f j cv tail hv hr mr hF
      exact ⟨_,_,_,_,.cons e g cu d,w,by omega,by linarith only [hs]⟩

private theorem end_le {L R : Fin (m+1) → ℝ}
    (hadj : Trade.Adj L R) (hlt : ∀ i, L i < R i) : R 0 ≤ R (Fin.last m) := by
  induction m with
  | zero => exact le_rfl
  | succ m ih =>
    have q := ih (L:=fun i => L i.succ) (R:=fun i => R i.succ)
      (fun i => hadj i.succ) (fun i => hlt _)
    have h : L (Fin.succ 0) = R 0 := hadj 0
    exact h.ge.trans ((hlt _).le.trans q)

private theorem split_repeated {L R : Fin (m+1) → ℝ}
    (p : Seg X (front X K (L 0)) F (L 0) (R (Fin.last m)) k s)
    (hadj : Trade.Adj L R) (hlt : ∀ i, L i < R i)
    (hmass : ∀ i, 6*K < binCount X (L i) (R i))
    (_hC : 0 ≤ C) (hF : ∀ {a b}, Bin X a b → cap X (2*K) a b → |F a b| ≤ C) :
    ∃ (j : Fin (m+1) → ℕ) (v : Fin (m+1) → ℝ),
      (∀ i, Seg X (cap X (2*K)) F (L i) (R i) (j i) (v i)) ∧
      (∑ i, j i) + m = k ∧ s ≤ (∑ i, v i) + 5*(m:ℝ)*C := by
  induction m generalizing k s with
  | zero =>
    refine ⟨fun _ => k,fun _ => s,?_,by simp,by simp⟩
    intro i
    rw [show i = 0 by omega]
    exact p.mono fun _ _ g => g.1
  | succ m ih =>
    let L' := fun i : Fin (m+1) => L i.succ
    let R' := fun i : Fin (m+1) => R i.succ
    have adj : Trade.Adj L' R' := fun i => hadj i.succ
    have lt : ∀ i, L' i < R' i := fun i => hlt _
    have hj : L' 0 = R 0 := hadj 0
    have he := end_le adj lt
    have hr : R 0 < R' (Fin.last m) := hj.ge.trans_lt ((lt 0).trans_le he)
    have mr : 2*K < binCount X (R 0) (R' (Fin.last m)) := by
      rw [← hj,count_add X (lt 0).le he]
      have h : 6*K < binCount X (L' 0) (R' 0) := hmass _
      omega
    obtain ⟨a,b,y,z,q,w,hk,hs⟩ := split_one p (hlt 0) hr (hmass 0) mr hF
    rw [← hj] at w
    obtain ⟨j,v,ps,hj',hv⟩ := ih w adj lt (fun i => hmass _)
    refine ⟨Fin.cases a j,Fin.cases y v,?_,?_,?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => exact q
      | succ i => simpa only [Fin.cases_succ] using ps i
    · rw [Fin.sum_univ_succ]
      simp only [Fin.cases_zero,Fin.cases_succ]
      omega
    · rw [Fin.sum_univ_succ]
      simp only [Fin.cases_zero,Fin.cases_succ,Nat.cast_succ]
      linarith only [hs,hv]

/-- Insert all fixed block boundaries. At each boundary three bins become two,
so the total number of bins drops by exactly one and the reward drops by at
most five times the uniform single-bin bound. -/
theorem split_blocks {L R : Fin (m+1) → ℝ}
    (p : Seg X (cap X K) F (L 0) (R (Fin.last m)) k s)
    (hadj : Trade.Adj L R) (hlt : ∀ i, L i < R i)
    (hmass : ∀ i, 6*K < binCount X (L i) (R i))
    (hC : 0 ≤ C) (hF : ∀ {a b}, Bin X a b → cap X (2*K) a b → |F a b| ≤ C) :
    ∃ (j : Fin (m+1) → ℕ) (v : Fin (m+1) → ℝ),
      (∀ i, Seg X (cap X (2*K)) F (L i) (R i) (j i) (v i)) ∧
      (∑ i, j i) + m = k ∧ s ≤ (∑ i, v i) + 5*(m:ℝ)*C :=
  split_repeated (p.mono fun _ _ g => ⟨twice g,fun _ => g⟩) hadj hlt hmass hC hF

end OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment
