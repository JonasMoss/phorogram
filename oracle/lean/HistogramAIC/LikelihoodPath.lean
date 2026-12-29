module
public import HistogramAIC.LikelihoodBlocks
import Mathlib.Tactic

/-! Fixed-count operations on observed-cut paths.
See oracle/notes/likelihood-count.md, "Trading cuts for a long gap". -/
open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.HistogramAIC.LikelihoodPilot.Search.Trade

variable {n k : ℕ} {X : Sample n} {l r u v s d : ℝ}

def ht (X : Sample n) (l r : ℝ) := (binCount X l r : ℝ)/n/(r-l)
def trial (X : Sample n) (l r g : ℝ) := binCount X l r * Real.log g - n*(r-l)*g
def val (X : Sample n) (l r : ℝ) := trial X l r (ht X l r)

structure Edge (X : Sample n) (l r : ℝ) : Prop where
  lo : 0 ≤ l
  hi : r ≤ 1
  start : l = 0 ∨ ∃ i, X i = l
  stop : r = 1 ∨ ∃ i, X i = r
  width : 1/(n:ℝ) ≤ r-l
  occ : ∃ i, X i ∈ Ioc l r

theorem Edge.lt (e : Edge X l r) : l < r := by
  obtain ⟨_,h⟩ := e.occ
  exact h.1.trans_le h.2

theorem Edge.join (e : Edge X l u) (f : Edge X u r) : Edge X l r := by
  obtain ⟨i,h⟩ := e.occ
  exact ⟨e.lo,f.hi,e.start,f.stop,by linarith [e.width,f.lt],i,h.1,h.2.trans f.lt.le⟩

theorem Edge.pos (e : Edge X l r) : 0 < ht X l r := by
  obtain ⟨i,h⟩ := e.occ
  have hc : 0 < binCount X l r := Finset.sum_pos' (fun _ _ => Nat.zero_le _)
    ⟨i,Finset.mem_univ _,by simp [h]⟩
  have hn := i.pos
  have := sub_pos.mpr e.lt
  unfold ht
  positivity

theorem Edge.mass (e : Edge X l r) : n*(r-l)*ht X l r = binCount X l r := by
  obtain ⟨i,_⟩ := e.occ
  have hn := i.pos
  have := sub_pos.mpr e.lt
  unfold ht
  field_simp

theorem Edge.diff (e : Edge X l r) (hg : 0 < u) :
    val X l r - trial X l r u =
      n*(r-l)*(ht X l r * Real.log (ht X l r/u) - ht X l r + u) := by
  unfold val trial
  rw [Real.log_div e.pos.ne' hg.ne', ← e.mass]
  ring

theorem Edge.opt (e : Edge X l r) (hg : 0 < u) : trial X l r u ≤ val X l r := by
  rw [← sub_nonneg,e.diff hg]
  refine mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr e.lt.le)) ?_
  have h := Real.log_le_sub_one_of_pos (div_pos hg e.pos)
  rw [Real.log_div hg.ne' e.pos.ne'] at h
  have h' := mul_le_mul_of_nonneg_left h e.pos.le
  rw [mul_sub _ (u / _) 1, mul_div_cancel₀ _ e.pos.ne'] at h'
  rw [Real.log_div e.pos.ne' hg.ne']
  linarith

theorem add_trial (hl : l ≤ u) (hr : u ≤ r) (X : Sample n) (g : ℝ) :
    trial X l r g = trial X l u g + trial X u r g := by
  have h : binCount X l r = binCount X l u + binCount X u r := by
    unfold binCount
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [mem_Ioc]
    split_ifs <;> first | rfl | exfalso; grind
  unfold trial
  rw [h,Nat.cast_add]
  ring

/-- Each edge carries its maximised Poisson score and a nonnegative
charge. A charge below one certifies eligibility for pooling. -/
inductive Path (X : Sample n) (w : ℝ → ℝ → ℝ) : ℝ → ℝ → ℕ → ℝ → ℝ → Prop
  | nil (x : ℝ) : Path X w x x 0 0 0
  | cons {l u r : ℝ} {k : ℕ} {s d : ℝ} (e : Edge X l u) (p : Path X w u r k s d) :
      Path X w l r (k+1) (val X l u+s) (w l u+d)

variable {w : ℝ → ℝ → ℝ}

theorem Path.append {m : ℕ} {t a : ℝ} (p : Path X w l u k s d) (q : Path X w u r m t a) :
    Path X w l r (k+m) (s+t) (d+a) := by
  induction p with
  | nil => simpa using q
  | cons e _ ih =>
    rw [Nat.succ_add,add_assoc,add_assoc]
    exact .cons e (ih q)

theorem single (w : ℝ → ℝ → ℝ) (e : Edge X l r) :
    Path X w l r 1 (val X l r) (w l r) := by
  simpa using Path.cons e (Path.nil (X:=X) (w:=w) r)

theorem Path.nonneg (hw : ∀ l r, 0 ≤ w l r) (p : Path X w l r k s d) : 0 ≤ d := by
  induction p with
  | nil => exact le_rfl
  | cons _ _ ih => exact add_nonneg (hw _ _) ih

structure Budget (X : Sample n) (w : ℝ → ℝ → ℝ) (B : ℝ) : Prop where
  low : ∀ l r, 0 ≤ w l r
  high : ∀ l r, w l r ≤ 1
  merge : ∀ {l u r}, Edge X l u → Edge X u r → w l u < 1 → w u r < 1 →
    val X l u + val X u r ≤ val X l r + B

theorem compress {B : ℝ} (h : Budget X w B) (p : Path X w l r k s d)
    (hk : 2*d+1 < k) :
    ∃ t a, Path X w l r (k-1) t a ∧ s ≤ t+B ∧ a ≤ d+1 := by
  induction k using Nat.strong_induction_on generalizing l s d with
  | ind k ih =>
    have hd := p.nonneg h.low
    cases p with
    | nil => norm_num at hk
    | @cons l u _ m s d e q =>
      cases q with
      | nil => norm_num at hk; linarith
      | @cons _ v _ j t a f z =>
        push_cast at hk
        by_cases hc : w l u < 1 ∧ w u v < 1
        · refine ⟨_,_,Path.cons (e.join f) z,?_,?_⟩
          · linarith [h.merge e f hc.1 hc.2]
          · linarith [h.high l v,h.low l u,h.low u v]
        have hh : 1 ≤ w l u + w u v := by
          push Not at hc
          by_cases hu : w l u < 1
          · linarith [hc hu,h.low l u]
          linarith [h.low u v]
        have hj : 2*a+1 < j := by linarith
        have hj' : 0 < j := by exact_mod_cast (show (0:ℝ) < j by linarith [z.nonneg h.low])
        obtain ⟨t',a',p',hs,ha⟩ := ih j (by omega) z hj
        have pp := Path.cons e (Path.cons f p')
        rw [show j-1+1+1 = j+2-1 by omega] at pp
        exact ⟨_,_,pp,by linarith,by linarith⟩

def Adj (L R : Fin (k+1) → ℝ) := ∀ i : Fin k, L i.succ = R i.castSucc

theorem of_rows (w : ℝ → ℝ → ℝ) {L R : Fin (k+1) → ℝ}
    (e : ∀ i, Edge X (L i) (R i)) (h : Adj L R) :
    Path X w (L 0) (R (Fin.last k)) (k+1)
      (∑ i, val X (L i) (R i)) (∑ i, w (L i) (R i)) := by
  induction k with
  | zero => simpa [Fin.last] using single w (e 0)
  | succ k ih =>
    have p := ih (L:=fun i => L i.succ) (R:=fun i => R i.succ)
      (fun i => e _) (fun i => h i.succ)
    rw [Fin.sum_univ_succ,Fin.sum_univ_succ (f:=fun i => w (L i) (R i))]
    change Path X w (L (Fin.succ 0)) _ _ _ _ at p
    rw [h 0, Fin.castSucc_zero] at p
    exact .cons (e 0) p

theorem edit {L R : Fin (k+1) → ℝ}
    (e : ∀ i, Edge X (L i) (R i)) (h : Adj L R) (i : Fin (k+1))
    {m : ℕ} (p : Path X w (L i) (R i) m s d) :
    ∃ t a, Path X w (L 0) (R (Fin.last k)) (k+m) t a ∧
      t + val X (L i) (R i) = (∑ j, val X (L j) (R j)) + s ∧
      a + w (L i) (R i) = (∑ j, w (L j) (R j)) + d := by
  induction k with
  | zero =>
    rw [show i = 0 by omega] at p ⊢
    refine ⟨_,_,by simpa [Fin.last] using p,?_,?_⟩ <;> simp [add_comm]
  | succ k ih =>
    let L' := fun j : Fin (k+1) => L j.succ
    let R' := fun j : Fin (k+1) => R j.succ
    have e' : ∀ j, Edge X (L' j) (R' j) := fun j => e _
    have h' : Adj L' R' := fun j => h j.succ
    have hj : L' 0 = R 0 := h 0
    rw [Fin.sum_univ_succ,Fin.sum_univ_succ (f:=fun j => w (L j) (R j))]
    cases i using Fin.cases with
    | zero =>
      have q := of_rows w e' h'
      rw [hj] at q
      have z := p.append q
      rw [Nat.add_comm m] at z
      refine ⟨_,_,z,?_,?_⟩ <;> unfold L' R' <;> ring
    | succ i =>
      obtain ⟨t,a,q,ht,ha⟩ := ih e' h' i p
      rw [hj] at q
      rw [Nat.succ_add k m]
      refine ⟨_,_,Path.cons (e 0) q,?_,?_⟩
      · unfold L' R' at ht; linarith
      · unfold L' R' at ha; linarith

theorem rows (p : Path X w l r (k+1) s d) :
    ∃ L R : Fin (k+1) → ℝ, L 0 = l ∧ R (Fin.last k) = r ∧
      (∀ i, Edge X (L i) (R i)) ∧ Adj L R ∧ (∑ i, val X (L i) (R i)) = s := by
  induction k generalizing l s d with
  | zero =>
    cases p with
    | cons e q =>
      cases q
      exact ⟨fun _ => _, fun _ => _,rfl,rfl,fun _ => e,fun i => i.elim0,by simp⟩
  | succ k ih =>
    cases p with
    | @cons l u _ _ s d e q =>
      obtain ⟨L,R,hl,hr,he,hj,hs⟩ := ih q
      refine ⟨Fin.cases l L,Fin.cases u R,by simp,?_,?_,?_,?_⟩
      · rw [show Fin.last (k+1) = (Fin.last k).succ from rfl]; simpa only [Fin.cases_succ] using hr
      · intro i; cases i using Fin.cases <;> simp [e,he]
      · intro i; cases i using Fin.cases with
        | zero => simp only [Fin.castSucc_zero, Fin.cases_zero, Fin.cases_succ]; exact hl
        | succ j => simp only [← Fin.succ_castSucc, Fin.cases_succ]; exact hj j
      · rw [Fin.sum_univ_succ]; simp [hs]

variable {c : Cuts n k} [NeZero n]

theorem edges (h : Valid c X) (i : Fin (k+1)) : Edge X (left c X i) (right c X i) := by
  refine ⟨(bins h).lo i,(bins h).hi i,?_,?_,h.2.1 i,h.2.2 i⟩
  · cases i using Fin.cases with
    | zero => exact Or.inl rfl
    | succ j => exact Or.inr ⟨c j,by simp [left]⟩
  · cases i using Fin.lastCases with
    | last => simp [right]
    | cast j => exact Or.inr ⟨c j,by simp [right]⟩

theorem value_eq (h : Valid c X) :
    (∑ i, val X (left c X i) (right c X i)) = loglik c X - n := by
  let a := bins h
  have he (i : Fin (k+1)) : val X (left c X i) (right c X i) =
      (a.count i:ℝ) * Real.log (a.height i) - a.count i := by
    unfold val trial
    rw [(edges h i).mass]
    rfl
  simp_rw [he]
  rw [Finset.sum_sub_distrib,← Nat.cast_sum,a.total]
  congr 1
  have hs (i : Fin (k+1)) : (a.count i:ℝ)*Real.log (a.height i) =
      ∑ t, if X t ∈ Ioc (left c X i) (right c X i) then Real.log (a.height i) else 0 := by
    change (binCount X _ _:ℝ)*_ = _
    unfold binCount
    push_cast
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro t _
    split <;> simp
  simp_rw [hs]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  obtain ⟨i,hi,hu⟩ := cover h _ (h.1 t)
  rw [Finset.sum_eq_single i,ite_eq_left hi]
  · exact congrArg Real.log (a.hist_eq (h.1 t) hi).symm
  · exact fun j _ hj => ite_eq_right fun h' => hj (hu j h')
  · simp

theorem realise (hx : ∀ i, X i ∈ Ioc (0:ℝ) 1) (p : Path X w 0 1 (k+1) s d) :
    ∃ c : Cuts n k, Valid c X ∧ loglik c X - n = s := by
  obtain ⟨L,R,hl,hr,he,hj,hs⟩ := rows p
  have hu (i : Fin k) : ∃ t, X t = R i.castSucc := by
    rcases (he i.castSucc).stop with h|h
    · have g := he i.succ
      linarith [g.lt,g.hi,hj i]
    exact h
  choose c hc using hu
  have hL : left c X = L := by
    ext i
    cases i using Fin.cases with
    | zero => exact hl.symm
    | succ j => simp [left,hc,hj j]
  have hR : right c X = R := by
    ext i
    cases i using Fin.lastCases with
    | last => simp [right,hr]
    | cast j => simp [right,hc]
  have hv : Valid c X := by
    unfold Valid
    rw [hL,hR]
    exact ⟨hx,fun i => (he i).width,fun i => (he i).occ⟩
  exact ⟨c,hv,by rw [← value_eq hv,hL,hR,hs]⟩


omit [NeZero n] in
theorem recover {B : ℝ} (h : Budget X w B) (hb : 0 ≤ B)
    {m : ℕ} (hm : 1 ≤ m) (hm' : m ≤ 3) (p : Path X w l r (k+m) s d)
    (hd : 2*d < (k:ℝ)-7+2*m) :
    ∃ t a, Path X w l r (k+1) t a ∧ s ≤ t+2*B := by
  interval_cases m
  · exact ⟨s,d,p,by linarith⟩
  · norm_num at hd
    obtain ⟨t,a,q,hs,_⟩ := compress h p (by push_cast; linarith)
    exact ⟨_,_,q,by linarith⟩
  · norm_num at hd
    obtain ⟨t,a,q,hs,ha⟩ := compress h p (by push_cast; linarith)
    change Path X w l r (k+2) t a at q
    obtain ⟨t',a',q',hs',_⟩ := compress h q (by push_cast; linarith)
    exact ⟨_,_,q',by linarith⟩

/-- A local gain above two pooling costs is impossible at the MLE
when the original charge leaves enough eligible neighbours. -/
theorem no_gain {B : ℝ} (h : Budget X w B) (hb : 0 ≤ B)
    (hv : Valid (mle n k X) X)
    (hd : 2*(∑ j, w (left (mle n k X) X j) (right (mle n k X) X j)) < (k:ℝ)-7)
    (i : Fin (k+1)) {m : ℕ} (hm : 1 ≤ m) (hm' : m ≤ 3)
    (p : Path X w (left (mle n k X) X i) (right (mle n k X) X i) m s d)
    (ha : d ≤ m) :
    s ≤ val X (left (mle n k X) X i) (right (mle n k X) X i) + 2*B := by
  obtain ⟨t,a,q,ht,ha'⟩ := edit (edges hv) (fun j => by simp [left,right]) i p
  obtain ⟨z,b,g,hz⟩ := recover h hb hm hm' q (by linarith [h.low (left (mle n k X) X i) (right (mle n k X) X i)])
  rw [show left (mle n k X) X 0 = 0 from rfl, show right (mle n k X) X (Fin.last k) = 1
    by simp [right]] at g
  obtain ⟨c,hc,he⟩ := realise hv.1 g
  rw [value_eq hv] at ht
  linarith [(exact_mle hc).2]

end OracleCount.HistogramAIC.LikelihoodPilot.Search.Trade
