module
public import HistogramAIC.LikelihoodSegment
import Mathlib.Tactic

/-! Removing artificial boundaries by merging their two incident bins.
See oracle/notes/likelihood-count.md, "Concentration on the price mesh in Lean". -/
open Set
noncomputable section
@[expose] public section
namespace OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment

variable {n K k j m : ℕ} {X : Sample n} {l u r v s t C : ℝ} {F : ℝ → ℝ → ℝ}

private theorem relax_cap (h : cap X K l r) : cap X (2*K) l r := by
  unfold cap at *
  omega

/-- Absorb an extra bin at the right end, discarding the artificial cut at u. -/
theorem Seg.absorb (p : Seg X (cap X K) F l u k s)
    (f : Bin X u r) (hf : cap X K u r)
    (bd : ∀ {a b}, Bin X a b → cap X (2*K) a b → |F a b| ≤ C) :
    ∃ y, Seg X (cap X (2*K)) F l r k y ∧ s + F u r - 3*C ≤ y := by
  induction p with
  | @single a b e h =>
    obtain ⟨i,hi⟩ := e.occ
    have g : Bin X a r := ⟨by linarith [e.width,f.lt],i,hi.1,hi.2.trans f.lt.le⟩
    have hg : cap X (2*K) a r := by
      unfold cap at *
      rw [count_add X e.lt.le f.lt.le]
      omega
    refine ⟨_, .single g hg, ?_⟩
    linarith [(abs_le.mp (bd e (relax_cap h))).2, (abs_le.mp (bd f (relax_cap hf))).2,
      (abs_le.mp (bd g hg)).1]
  | cons e h c _ ih =>
    obtain ⟨y,p',hy⟩ := ih f hf
    exact ⟨_, .cons e (relax_cap h) c p', by linarith⟩

/-- A nonempty tail leaves the first bin untouched when the next block is joined.
This prevents repeated merging from increasing the cap beyond twice K. -/
private inductive Front (X : Sample n) (K : ℕ) (F : ℝ → ℝ → ℝ) :
    ℝ → ℝ → ℕ → ℝ → Prop
  | cons {l u r : ℝ} {k : ℕ} {s : ℝ} (e : Bin X l u) (h : cap X K l u)
      (cut : ∃ i, X i = u) (tail : Seg X (cap X (2*K)) F u r k s) :
      Front X K F l r (k+1) (F l u+s)

private theorem front_of_big (p : Seg X (cap X K) F l r k s) (big : K < binCount X l r) :
    Front X K F l r k s := by
  cases p with
  | single _ h => exact False.elim (Nat.not_le.mpr big h)
  | cons e h c q => exact .cons e h c (q.mono fun _ _ => relax_cap)

theorem Seg.append {ok : ℝ → ℝ → Prop} (p : Seg X ok F l u k s)
    (cut : ∃ i, X i = u) (q : Seg X ok F u r j t) :
    Seg X ok F l r (k+j) (s+t) := by
  induction p with
  | single e h => rw [Nat.add_comm]; exact .cons e h cut q
  | cons e h c _ ih =>
    rw [Nat.succ_add, add_assoc]
    exact .cons e h c (ih cut q)

private theorem Front.prepend (p : Seg X (cap X K) F l u k s) (big : K < binCount X l u)
    (q : Front X K F u r j t)
    (bd : ∀ {a b}, Bin X a b → cap X (2*K) a b → |F a b| ≤ C) :
    ∃ i y, Front X K F l r i y ∧ i+1 = k+j ∧ s+t-3*C ≤ y := by
  cases p with
  | single _ h => exact False.elim (Nat.not_le.mpr big h)
  | cons e h c p' =>
    cases q with
    | cons f g d q' =>
      obtain ⟨y,z,hy⟩ := p'.absorb f g bd
      exact ⟨_,_,.cons e h c (z.append d q'),by omega,by linarith⟩

variable {L R : Fin (m+1) → ℝ} {counts : Fin (m+1) → ℕ} {scores : Fin (m+1) → ℝ}

private theorem join_front (adj : Trade.Adj L R)
    (big : ∀ i, K < binCount X (L i) (R i))
    (paths : ∀ i, Seg X (cap X K) F (L i) (R i) (counts i) (scores i))
    (bd : ∀ {a b}, Bin X a b → cap X (2*K) a b → |F a b| ≤ C) :
    ∃ i y, Front X K F (L 0) (R (Fin.last m)) i y ∧
      i+m = ∑ a, counts a ∧ (∑ a, scores a) - 3*(m:ℝ)*C ≤ y := by
  induction m with
  | zero =>
    simpa [Fin.last] using (show ∃ i y, Front X K F (L 0) (R 0) i y ∧
      i = counts 0 ∧ scores 0 ≤ y from ⟨_,_,front_of_big (paths 0) (big 0),rfl,le_rfl⟩)
  | succ m ih =>
    obtain ⟨i,y,q,hk,hy⟩ := ih (L:=fun i => L i.succ) (R:=fun i => R i.succ)
      (counts:=fun i => counts i.succ) (scores:=fun i => scores i.succ)
      (fun i => adj i.succ) (fun i => big i.succ) (fun i => paths i.succ)
    change Front X K F (L (Fin.succ 0)) _ _ _ at q
    rw [adj 0, Fin.castSucc_zero] at q
    obtain ⟨j,z,p,hj,hz⟩ := q.prepend (paths 0) (big 0) bd
    refine ⟨j,z,p,?_,?_⟩
    · rw [Fin.sum_univ_succ]
      omega
    · rw [Fin.sum_univ_succ, Nat.cast_succ]
      linarith

/-- Join m+1 consecutive blocks. Each removed artificial cut costs exactly
one bin and at most 3C in score. All remaining interior cuts are observed. -/
theorem join_blocks (adj : Trade.Adj L R)
    (big : ∀ i, K < binCount X (L i) (R i))
    (paths : ∀ i, Seg X (cap X K) F (L i) (R i) (counts i) (scores i))
    (bd : ∀ {a b}, Bin X a b → cap X (2*K) a b → |F a b| ≤ C) :
    ∃ i y, Seg X (cap X (2*K)) F (L 0) (R (Fin.last m)) i y ∧
      i+m = ∑ a, counts a ∧ (∑ a, scores a) - 3*(m:ℝ)*C ≤ y := by
  obtain ⟨i,y,p,hk,hy⟩ := join_front adj big paths bd
  cases p with
  | cons e h c q => exact ⟨_,_,.cons e (relax_cap h) c q,hk,hy⟩

end OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment
