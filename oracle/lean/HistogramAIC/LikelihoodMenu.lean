module
public import HistogramAIC.LikelihoodSegment
import Mathlib.Tactic

/-! Finite menus of capped histogram paths.
See oracle/notes/likelihood-count.md, "Concentration on the price mesh in Lean". -/
open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment

variable {n k K b : ℕ} {X : Sample n} {l r s : ℝ}
  {ok : ℝ → ℝ → Prop} {F : ℝ → ℝ → ℝ}

theorem Bin.count (e : Bin X l r) : 1 ≤ binCount X l r := by
  obtain ⟨i,h⟩ := e.occ
  exact Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨i,Finset.mem_univ _,by simp [h]⟩

theorem Seg.count (p : Seg X ok F l r k s) : k ≤ binCount X l r := by
  induction p with
  | single e _ => exact e.count
  | cons e _ _ t ih =>
    rw [count_add X e.lt.le t.lt.le]
    have := e.count
    omega

def scores (X : Sample n) (F : ℝ → ℝ → ℝ) : ℕ → ℝ → ℝ → Finset (ℝ × ℝ)
  | 0, _, _ => ∅
  | d+1, a, z => insert (1,F a z) (Finset.univ.biUnion fun i : Fin n =>
      (scores X F d (X i) z).image fun v => (v.1+1,F a (X i)+v.2))

private theorem listed (p : Seg X ok F l r k s) {d : ℕ} (h : k ≤ d) :
    ((k:ℝ),s) ∈ scores X F d l r := by
  induction p generalizing d with
  | single e _ => cases d with
    | zero => omega
    | succ => simp [scores]
  | @cons a u z j t e _ c _ ih =>
    obtain ⟨i,rfl⟩ := c
    cases d with
    | zero => omega
    | succ d =>
      rw [scores,Nat.cast_add,Nat.cast_one]
      exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
        ⟨i,Finset.mem_univ _,Finset.mem_image.mpr ⟨_,ih (d:=d) (by omega),rfl⟩⟩)

open scoped Classical in
def choices (X : Sample n) (K : ℕ) (F : ℝ → ℝ → ℝ) (l r : ℝ) :=
  (scores X F (binCount X l r) l r).filter fun v : ℝ × ℝ =>
    ∃ j : ℕ, v.1 = (j:ℝ) ∧ Seg X (cap X K) F l r j v.2

theorem mem_choices {v : ℝ × ℝ} : v ∈ choices X K F l r ↔
    ∃ j : ℕ, v.1 = (j:ℝ) ∧ Seg X (cap X K) F l r j v.2 := by
  classical
  rw [choices,Finset.mem_filter]
  refine and_iff_right_of_imp ?_
  rintro ⟨j,h,p⟩
  simpa only [← h,Prod.mk.eta] using listed p p.count

def offset (X : Sample n) (t : ℝ) :=
  (n:ℝ)*(t/2+t^2/2) - ∑ i, if X i ≤ t then Real.log (density (X i)) else 0

def gain (X : Sample n) (l r : ℝ) :=
  if 0 ≤ l ∧ r ≤ 1 then Trade.val X l r + offset X r - offset X l else 0

def menu (X : Sample n) (K : ℕ) (L R : Fin b → ℝ) : Menu b where
  paths i := let a := choices X K (gain X) (L i) (R i)
             if a.Nonempty then a else {(0,0)}
  nonempty i := by dsimp; split <;> simp_all

theorem Seg.winner {L R : Fin b → ℝ} {i : Fin b}
    (p : Seg X (cap X K) (gain X) (L i) (R i) k s) (q : ℝ) :
    ∃ j : ℕ, ((menu X K L R).best q i).1 = j ∧
      Seg X (cap X K) (gain X) (L i) (R i) j ((menu X K L R).best q i).2 := by
  have h : (choices X K (gain X) (L i) (R i)).Nonempty :=
    ⟨(k,s),mem_choices.mpr ⟨k,rfl,p⟩⟩
  apply mem_choices.mp
  simpa only [menu,ite_eq_left h] using ((menu X K L R).wins q i).1

theorem Seg.raw (p : Seg X ok (gain X) l r k s) (hl : 0 ≤ l) (hr : r ≤ 1)
    (a : l = 0 ∨ ∃ i, X i = l) (z : r = 1 ∨ ∃ i, X i = r) :
    Trade.Path X (fun _ _ => 0) l r k (s-offset X r+offset X l) 0 := by
  induction p with
  | single e _ =>
    rw [gain,ite_eq_left ⟨hl,hr⟩]
    convert Trade.single (fun _ _ => 0) (X:=X) ⟨hl,hr,a,z,e.width,e.occ⟩ using 1
    ring
  | cons e _ c t ih =>
    have hu := t.lt.le.trans hr
    rw [gain,ite_eq_left ⟨hl,hu⟩]
    convert Trade.Path.cons ⟨hl,hu,a,.inr c,e.width,e.occ⟩
      (ih (hl.trans e.lt.le) hr (.inr c) z) using 1 <;> ring

theorem centered_rows {L R : Fin (k+1) → ℝ}
    (e : ∀ i, Trade.Edge X (L i) (R i)) (h : Trade.Adj L R)
    (hc : ∀ i, cap X K (L i) (R i)) :
    Seg X (cap X K) (gain X) (L 0) (R (Fin.last k)) (k+1)
      ((∑ i, Trade.val X (L i) (R i)) + offset X (R (Fin.last k)) - offset X (L 0)) := by
  induction k with
  | zero =>
    simpa [Fin.last,gain,(e 0).lo,(e 0).hi] using
      Seg.single (F:=gain X) ⟨(e 0).width,(e 0).occ⟩ (hc 0)
  | succ k ih =>
    have p := ih (L:=fun i => L i.succ) (R:=fun i => R i.succ)
      (fun i => e _) (fun i => h i.succ) (fun i => hc _)
    have ha : L (Fin.succ 0) = R 0 := h 0
    have cut : ∃ i, X i = R 0 := (e 0).stop.resolve_left (by
      have g := e (Fin.succ 0)
      linarith [g.lt,g.hi])
    rw [ha] at p
    rw [Fin.sum_univ_succ]
    convert Seg.cons ⟨(e 0).width,(e 0).occ⟩ (hc 0) cut p using 1
    all_goals simp [gain,(e 0).lo,(e 0).hi,Fin.succ_last]
    ring

variable [NeZero n]

theorem train_eq (h : Valid (mle n k X) X) :
    train k X = loglik (mle n k X) X - n + offset X 1 - offset X 0 := by
  have ha (i : Fin n) : logRatio (fitAt n k) (X,X i) =
      Real.log ((entry (reduced n) k X).bins.hist (X i)) - Real.log (density (X i)) := by
    have hn : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
    have hp : 0 < (entry (reduced n) k X).bins.hist (X i) :=
      lt_of_lt_of_le (by positivity) ((entry (reduced n) k X).bins.bounds (h.1 i)).1
    exact Real.log_div hp.ne' (show density (X i) ≠ 0 by unfold density; linarith [(h.1 i).1])
  unfold train
  simp_rw [ha]
  rw [Finset.sum_sub_distrib]
  have he : (∑ i, Real.log ((entry (reduced n) k X).bins.hist (X i))) =
      loglik (mle n k X) X := by
    unfold entry
    rw [dite_eq_left h]
    rfl
  rw [he]
  simp [offset,fun i => (h.1 i).2,fun i => not_le.mpr (h.1 i).1]
  ring

theorem fitted (h : Valid (mle n k X) X)
    (hc : ∀ i, cap X K (left (mle n k X) X i) (right (mle n k X) X i)) :
    Seg X (cap X K) (gain X) 0 1 (k+1) (train k X) := by
  have p := centered_rows (Trade.edges h) (fun i => by simp [left,right]) hc
  rw [train_eq h]
  rw [Trade.value_eq h] at p
  simpa only [left,right,Fin.cases_zero,Fin.lastCases_last] using p

end OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment
