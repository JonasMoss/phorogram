module
public import HistogramAIC.LikelihoodMergePrice
import Mathlib.Tactic

/-! Transfer local optimality to retained triples.
See oracle/notes/likelihood-count.md, "Concentration on the price mesh in Lean". -/
open Set Real Filter
open scoped Topology NNReal
noncomputable section
@[expose] public section
namespace OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation.Width.Short

open Rate PoissonGrid Broad

namespace Retain

variable {n k K m : ℕ} {X : Sample n} {l r x y s A B : ℝ}
    {bins : List (ℝ × ℝ)}

theorem full_cap (X : Sample n) (l r : ℝ) : cap X n l r := by
  unfold cap binCount
  rw [Finset.sum_boole,Nat.cast_id]
  simpa using Finset.card_filter_le Finset.univ (fun i => X i ∈ Ioc l r)

theorem ordered_rows {L R : Fin (k+1) → ℝ}
    (e : ∀ i, Trade.Edge X (L i) (R i)) (h : Trade.Adj L R) :
    ∃ a, Chain X n (L 0) (R (Fin.last k)) (k+1)
      (∑ i, gain X (L i) (R i)) a ∧ ∀ i, (L i,R i) ∈ a := by
  induction k with
  | zero =>
    refine ⟨[(L 0,R 0)],?_,fun i => by fin_cases i; simp⟩
    simpa [Fin.last] using Chain.single (X:=X) (l:=L 0) (r:=R 0)
      ⟨(e 0).width,(e 0).occ⟩ (full_cap X _ _)
  | succ k ih =>
    obtain ⟨a,p,all⟩ := ih (L:=fun i => L i.succ) (R:=fun i => R i.succ)
      (fun i => e _) (fun i => h i.succ)
    have ha : L (Fin.succ 0) = R 0 := h 0
    have cut : obs X (R 0) := (e 0).stop.resolve_left (by
      have g := e (Fin.succ 0)
      linarith [g.lt,g.hi])
    rw [ha,Fin.succ_last] at p
    rw [Fin.sum_univ_succ]
    refine ⟨(L 0,R 0)::a,.cons ⟨(e 0).width,(e 0).occ⟩ (full_cap X _ _) cut p,?_⟩
    intro i
    cases i using Fin.cases with
    | zero => exact List.mem_cons_self
    | succ j => exact List.mem_cons_of_mem _ (all j)

theorem inside (p : Chain X K A B m s bins) (h : (l,r) ∈ bins) :
    A ≤ l ∧ Bin X l r ∧ r ≤ B := by
  induction p with
  | single e _ =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp h)
    exact ⟨le_rfl,e,le_rfl⟩
  | cons e _ _ t ih =>
    rcases List.mem_cons.mp h with he|ht
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      exact ⟨le_rfl,e,t.lt.le⟩
    obtain ⟨a,b,c⟩ := ih ht
    exact ⟨e.lt.le.trans a,b,c⟩

theorem first (p : Chain X K A B m s bins) (h : (A,r) ∈ bins) :
    ∃ t, bins = (A,r)::t := by
  cases p with
  | single e _ => exact ⟨[],by rw [List.mem_singleton.mp h]⟩
  | cons e _ _ t =>
    rcases List.mem_cons.mp h with he|ht
    · exact ⟨_,by rw [he]⟩
    exact (e.lt.not_ge (inside t ht).1).elim

theorem triple (p : Chain X K A B m s bins) (h₁ : (l,x) ∈ bins)
    (h₂ : (x,y) ∈ bins) (h₃ : (y,r) ∈ bins) :
    ∃ pre post, bins = pre ++ (l,x)::(x,y)::(y,r)::post := by
  induction p with
  | single e _ =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp h₁)
    exact (e.lt.ne (Prod.mk.inj (List.mem_singleton.mp h₂)).1.symm).elim
  | @cons a u b m s tail e c cut t ih =>
    have hx := (inside (.cons e c cut t) h₁).2.1.lt
    have hy := (inside (.cons e c cut t) h₂).2.1.lt
    have ha := (inside (.cons e c cut t) h₁).1
    have ht₂ : (x,y) ∈ tail := (List.mem_cons.mp h₂).resolve_left
      (fun eq => (ha.trans_lt hx).ne (Prod.mk.inj eq).1.symm)
    have ht₃ : (y,r) ∈ tail := (List.mem_cons.mp h₃).resolve_left
      (fun eq => ((ha.trans_lt hx).trans hy).ne (Prod.mk.inj eq).1.symm)
    rcases List.mem_cons.mp h₁ with he|ht
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      obtain ⟨rest,rfl⟩ := first t ht₂
      have hr : (y,r) ∈ rest := (List.mem_cons.mp ht₃).resolve_left
        (fun eq => hy.ne (Prod.mk.inj eq).1.symm)
      cases t with
      | single _ _ => simp at hr
      | cons _ _ _ q =>
        obtain ⟨v,hv⟩ := first q hr
        exact ⟨[],v,by simp [hv]⟩
    obtain ⟨pre,post,eq⟩ := ih ht ht₂ ht₃
    exact ⟨(a,u)::pre,post,by rw [List.cons_append,eq]⟩

variable [NeZero n]

def kept (k : ℕ) (X : Sample n) := retained (left (mle n k X) X) (right (mle n k X) X)

theorem best (hv : Valid (mle n k X) X) :
    Replace.Best X n 0 1 (k+1) (train k X) := by
  intro t p
  obtain ⟨c,hc,he⟩ := Trade.realise hv.1
    (p.raw le_rfl le_rfl (.inl rfl) (.inl rfl))
  rw [train_eq hv]
  linarith [(exact_mle hc).2]

theorem original (hv : Valid (mle n k X) X) :
    ∃ a, Chain X n 0 1 (k+1) (train k X) a ∧
      ∀ l r, kept k X l r = 1 → (l,r) ∈ a := by
  let c := mle n k X
  obtain ⟨a,p,h⟩ := ordered_rows (Trade.edges hv) (fun i => by simp [left,right])
  have hz : left c X 0 = 0 := by simp [left]
  have ho : right c X (Fin.last k) = 1 := by simp [right]
  rw [← train_sum hv,hz,ho] at p
  refine ⟨a,p,?_⟩
  intro l r he
  unfold kept retained at he
  split at he
  · rename_i hu
    obtain ⟨i,rfl,rfl⟩ := hu
    exact h i
  norm_num at he

theorem local_best (hv : Valid (mle n k X) X)
    (h₁ : kept k X l x = 1) (h₂ : kept k X x y = 1) (h₃ : kept k X y r = 1) :
    Replace.Local X n l r x y := by
  obtain ⟨a,p,h⟩ := original hv
  obtain ⟨pre,post,rfl⟩ := triple p (h _ _ h₁) (h _ _ h₂) (h _ _ h₃)
  exact (Replace.extract p (best hv)).2.2

abbrev Edge := ℝ × ℝ

def missing (k : ℕ) (X : Sample n) (a : List Edge) :=
  (a.length:ℝ) - tally a (kept k X)

def clean (k : ℕ) (X : Sample n) (a b c : Edge) :=
  kept k X a.1 a.2 = 1 ∧ kept k X b.1 b.2 = 1 ∧ kept k X c.1 c.2 = 1

open scoped Classical in
def damage (k : ℕ) (X : Sample n) : List Edge → ℝ
  | a::b::c::t => (if clean k X a b c then 0 else 1) + damage k X (b::c::t)
  | _ => 0

theorem binary (k : ℕ) (X : Sample n) (a : Edge) :
    kept k X a.1 a.2 = 0 ∨ kept k X a.1 a.2 = 1 := by
  unfold kept retained
  split <;> simp

theorem miss_cons (a : Edge) (t : List Edge) :
    missing k X (a::t) = 1-kept k X a.1 a.2 + missing k X t := by
  simp [missing,tally]
  ring

theorem miss_tail (t : List Edge) :
    missing k X t.tail ≤ missing k X t := by
  cases t with
  | nil => exact le_rfl
  | cons a t =>
    rw [List.tail_cons,miss_cons]
    rcases binary k X a with h|h <;> linarith

theorem damage_sum (t : List Edge) : damage k X t ≤
    missing k X t + missing k X t.tail + missing k X t.tail.tail := by
  induction t with
  | nil => simp [damage,missing,tally]
  | cons a t ih =>
    cases t with
    | nil =>
      rcases binary k X a with h|h <;> simp [damage,missing,tally,h]
    | cons b t =>
      cases t with
      | nil =>
        rcases binary k X a with ha|ha <;> rcases binary k X b with hb|hb <;>
          norm_num [damage,missing,tally,ha,hb]
      | cons c t =>
        simp only [List.tail_cons,miss_cons] at ih ⊢
        rw [damage]
        rcases binary k X a with ha|ha <;> rcases binary k X b with hb|hb <;>
          rcases binary k X c with hc|hc <;> simp [clean,ha,hb,hc] at ih ⊢ <;> linarith

theorem damage_le (p : Chain X K A B m s bins) :
    damage k X bins ≤ 3*((m:ℝ)-tally bins (kept k X)) := by
  have he : bins.length = m := by
    induction p with
    | single => rfl
    | cons _ _ _ _ ih => simp [ih]
  have hx : missing k X bins = (m:ℝ)-tally bins (kept k X) := by rw [missing,he]
  rw [← hx]
  linarith [damage_sum (k:=k) (X:=X) bins,miss_tail (k:=k) (X:=X) bins,
    miss_tail (k:=k) (X:=X) bins.tail]

variable {L R : Fin (m+1) → ℝ} {C h H W : ℝ}

theorem paired_damage (g : Good X L R k K C h H) (ready : Pair.Ready X W) :
    ∃ (q : Fin (m+1) → ℕ) (a : Fin (m+1) → List (ℝ × ℝ)),
      (∀ i, Chain X (2*K) (L i) (R i) (q i) (tally (a i) (gain X)) (a i)) ∧
      (∑ i, q i) + m = k+1 ∧
      (∑ i, damage k X (a i)) ≤ 12*m ∧
      train k X ≤ (∑ i, tally (a i) (gain X)) + 9*m*C ∧
      |gap k X - ∑ i, tally (a i) (binGap X)| ≤ 9*m*gapBound n (2*K) (scanLevel n) := by
  have hn : (1:ℝ) ≤ n := by exact_mod_cast NeZero.pos n
  have hj : 1 ≤ scanLevel n := by
    unfold scanLevel
    linarith [log_nonneg (one_le_mul_of_one_le_of_one_le (by norm_num : (1:ℝ) ≤ 507)
      (one_le_pow₀ (n:=10) hn))]
  obtain ⟨q,a,ps,hq,hs,hv,hg⟩ := paired_retained g
    (fun hl hr e c => scan_gap (ready.2.scan _) ready.2.regular hj hl hr e c)
  refine ⟨q,a,ps,hq,?_,hv,hg⟩
  have hb := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => damage_le (k:=k) (ps i))
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Nat.cast_sum] at hb
  have he : (↑(∑ i, q i : ℕ):ℝ)+m = ↑(k+1:ℕ) := by exact_mod_cast hq
  unfold kept at hb
  linarith

theorem priced_damage (g : Good X L R k K C h H) (ready : Pair.Ready X W)
    {D : BlocksAt n} {P δ e B : ℝ}
    (br : (menu X (2*K) L R).Bracket D.mesh (↑(k+1:ℕ)) B δ)
    (base : ∀ q ∈ D.mesh, D.base X q = (menu X (2*K) L R).W q ∧ 0 ≤ q ∧ q ≤ P)
    (budget : 3*(m:ℝ)*C + 3*C*(B+m) + 9*m*C + P*m + δ*((↑(m+1:ℕ))*B) ≤ D.step*e)
    (price : P*m ≤ D.step*e) :
    ∃ (q : Fin (m+1) → ℕ) (a : Fin (m+1) → List (ℝ × ℝ)),
      (∀ i, Chain X (2*K) (L i) (R i) (q i) (tally (a i) (gain X)) (a i)) ∧
      (∑ i, q i) + m = k+1 ∧
      (∑ i, damage k X (a i)) ≤ 12*m ∧
      train k X ≤ (∑ i, tally (a i) (gain X)) + 9*m*C ∧
      |gap k X - ∑ i, tally (a i) (binGap X)| ≤ 9*m*gapBound n (2*K) (scanLevel n) ∧
      (∃ p ∈ D.mesh, (menu X (2*K) L R).W p ≤
        (∑ i, tally (a i) (gain X))-p*(↑(∑ i, q i : ℕ))+D.step*e) ∧
      (Motion D X k e (∑ i, tally (a i) (gain X)) (↑(∑ i, q i : ℕ)) → D.Local X k e) := by
  obtain ⟨q,a,ps,hq,hd,hv,hg⟩ := paired_damage g ready
  exact ⟨q,a,ps,hq,hd,hv,hg,g.price_paths (fun i => (ps i).seg) hq hv br base budget price⟩

end Retain

variable {n E D C P K : ℕ} {X : Sample n} {l r x y : ℝ}
    {i j : Fin n} {a : Fin (Pair.joins n+1)} {b : Fin (pieces n E)}

variable {k : ℕ}

theorem Flanks.retained [NeZero n] (h : Flanks n E P) (hD : 1 ≤ D) (hx : Regular X)
    (w : Window X (start a) (stop a) (scanLevel n))
    {m : ℕ} {s : ℝ} {pre post : List (ℝ × ℝ)}
    (path : Chain X K (start a) (stop a) m s
      (pre ++ (l,X i)::(X i,X j)::(X j,r)::post))
    (hv : Valid (mle n k X) X) (clean : Retain.clean k X (l,X i) (X i,X j) (X j,r))
    (tiny : Rate.mass n (X i) (X j) ≤ size n D)
    (high : price n C ≤ excess X (X i) (X j))
    (level : 1 + 4/size n P ≤ price n C)
    (longL : 2*n*longWidth n ≤ Rate.mass n l (X i))
    (longR : 2*n*longWidth n ≤ Rate.mass n (X j) r)
    (safe : X ∉ excluded n E D C P (i,j)) :
    ∃ b, (rule h.grid D P (price n C)).Initial X (lower E a b) (upper E a b) (i,j) := by
  have hl := (Retain.inside path (l:=l) (r:=X i) (by simp)).1
  have hr := (Retain.inside path (l:=X j) (r:=r) (by simp)).2.2
  have p : Replace.Local X n l r (X i) (X j) :=
    Retain.local_best hv clean.1 clean.2.1 clean.2.2
  obtain ⟨b,left,right⟩ := (h.grid.exceptions hD hx w (hl.trans p.first.lt.le)
    (p.last.lt.le.trans hr) p.mid tiny high).resolve_left
    (fun he => safe (.inl (.inl (.inl he))))
  exact ⟨b,h.activate hD hx w p hl hr tiny high left right level
    (fun k hk => safe (.inl (.inl (.inr (mem_iUnion.mpr ⟨k,hk⟩)))))
    (fun he => safe (.inl (.inr he))) (fun he => safe (.inr he)) longL longR (Retain.full_cap X l r)⟩

end OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation.Width.Short
