module
public import HistogramAIC.LikelihoodGoodBlocks
import Mathlib.Tactic

/-! Local gains from replacements on a nearly optimal priced path.
See oracle/notes/likelihood-count.md, "Concentration on the price mesh in Lean". -/
open Set Real Filter
open scoped Topology NNReal
noncomputable section
@[expose] public section
namespace OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation.Width.Short

open Rate PoissonGrid Broad

namespace Slack

variable {n K m j : ℕ} {X : Sample n} {l r x y A B s t p : ℝ}
  {a : List (ℝ × ℝ)}

def value (X : Sample n) (K : ℕ) (p B l : ℝ) :=
  if l = B then 0 else
    Menu.net p ((menu X K (fun _ : Fin 1 => l) (fun _ => B)).best p 0)

def cost (X : Sample n) (K : ℕ) (p B l r : ℝ) :=
  value X K p B l - value X K p B r - (gain X l r - p)

def suffix (X : Sample n) (K : ℕ) (B r : ℝ) :=
  r = B ∨ obs X r ∧ ∃ k u, Seg X (cap X K) (gain X) r B k u

theorem upper (q : Seg X (cap X K) (gain X) l B m s) :
    s - p*m ≤ value X K p B l := by
  rw [value,ite_eq_right q.lt.ne]
  let D := menu X K (fun _ : Fin 1 => l) (fun _ => B)
  have h : ((m:ℝ),s) ∈ choices X K (gain X) l B := mem_choices.mpr ⟨m,rfl,q⟩
  have he : (choices X K (gain X) l B).Nonempty := ⟨_,h⟩
  exact (D.wins p 0).2 _ (by simpa only [D,menu,ite_eq_left he] using h :
    ((m:ℝ),s) ∈ D.paths 0)

theorem attained (q : Seg X (cap X K) (gain X) l B m s) (p : ℝ) :
    ∃ k u, Seg X (cap X K) (gain X) l B k u ∧ value X K p B l = u-p*k := by
  obtain ⟨k,h,q'⟩ := Seg.winner (L:=fun _ : Fin 1 => l) (R:=fun _ => B) (i:=0) q p
  refine ⟨k,_,q',?_⟩
  rw [value,ite_eq_right q.lt.ne,Menu.net,h]

theorem extend (h : suffix X K B r) (q : Seg X (cap X K) (gain X) l r m s) :
    s - p*m + value X K p B r ≤ value X K p B l := by
  rcases h with rfl|⟨cut,k,u,z⟩
  · simpa [value] using upper (p:=p) q
  obtain ⟨k',u',z',eq⟩ := attained z p
  have ht := upper (p:=p) (q.append cut z')
  push_cast at ht
  rw [eq]
  linarith

theorem after (q : Chain X K A B m s a) (h : (l,r) ∈ a) : suffix X K B r := by
  induction q with
  | single =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp h)
    exact .inl rfl
  | cons _ _ cut tail ih =>
    rcases List.mem_cons.mp h with he|ht
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      exact .inr ⟨cut,_,_,tail.seg⟩
    exact ih ht

theorem nonneg (q : Chain X K A B m s a) (h : (l,r) ∈ a) :
    0 ≤ cost X K p B l r := by
  have hx := after q h
  have he : Seg X (cap X K) (gain X) l r 1 (gain X l r) := by
    clear hx
    induction q with
    | single e c =>
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp h)
      exact .single e c
    | cons e c _ _ ih =>
      rcases List.mem_cons.mp h with hh|ht
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj hh
        exact .single e c
      exact ih ht
  have := extend (p:=p) hx he
  unfold cost
  push_cast at this
  linarith

theorem sum_eq (q : Chain X K A B m s a) :
    tally a (cost X K p B) = value X K p B A - (s - p*m) := by
  induction q with
  | single =>
    simp [tally,cost,value]
  | cons e c cut tail ih =>
    rw [show ∀ b t F, tally (b::t) F = F b.1 b.2 + tally t F by simp [tally],ih,cost]
    push_cast
    ring


theorem block {b : ℕ} {L R : Fin b → ℝ} {i : Fin b}
    (q : Chain X K (L i) (R i) m s a) :
    tally a (cost X K p (R i)) ≤
      Menu.net p ((menu X K L R).best p i) - (s - p*m) := by
  rw [sum_eq q]
  obtain ⟨k,u,z,eq⟩ := attained q.seg p
  rw [eq]
  have h : ((k:ℝ),u) ∈ choices X K (gain X) (L i) (R i) := mem_choices.mpr ⟨k,rfl,z⟩
  have he : (choices X K (gain X) (L i) (R i)).Nonempty := ⟨_,h⟩
  refine sub_le_sub ?_ le_rfl
  exact ((menu X K L R).wins p i).2 _ (by simpa only [menu,ite_eq_left he] using h :
    ((k:ℝ),u) ∈ (menu X K L R).paths i)

theorem total {b : ℕ} {L R : Fin b → ℝ} {q : Fin b → ℕ}
    {bins : Fin b → List (ℝ × ℝ)} {ε : ℝ}
    (paths : ∀ i, Chain X K (L i) (R i) (q i) (tally (bins i) (gain X)) (bins i))
    (near : (menu X K L R).W p ≤
      (∑ i, tally (bins i) (gain X))-p*(↑(∑ i, q i : ℕ))+ε) :
    ∑ i, tally (bins i) (cost X K p (R i)) ≤ ε := by
  apply le_trans (Finset.sum_le_sum (fun i _ => block (p:=p) (paths i)))
  rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,← Nat.cast_sum]
  unfold Menu.W Menu.value at near
  linarith

abbrev Edge := ℝ × ℝ

def windows (f : Edge → Edge → Edge → ℝ) : List Edge → ℝ
  | a::b::c::t => f a b c + windows f (b::c::t)
  | _ => 0

theorem triple_sum {F : ℝ → ℝ → ℝ} {f : Edge → Edge → Edge → ℝ}
    (pos : ∀ b ∈ a, 0 ≤ F b.1 b.2)
    (step : ∀ pre b c d post, a = pre ++ b::c::d::post →
      f b c d ≤ F b.1 b.2 + F c.1 c.2 + F d.1 d.2) :
    windows f a ≤ tally a F + tally a.tail F + tally a.tail.tail F := by
  induction a with
  | nil => simp [windows,tally]
  | cons b t ih =>
    have hb := pos b (by simp)
    have ht := ih (fun c hc => pos c (List.mem_cons_of_mem _ hc))
      (fun pre c d e post eq => step (b::pre) c d e post (by simp [eq]))
    cases t with
    | nil => simpa [windows,tally] using hb
    | cons c t =>
      have hc := pos c (by simp)
      cases t with
      | nil =>
        simp [windows,tally]
        linarith
      | cons d t =>
        have h := step [] b c d t rfl
        rw [windows]
        simp only [List.tail_cons,tally,List.map_cons,List.sum_cons] at ht ⊢
        linarith

theorem triple_le {F : ℝ → ℝ → ℝ} {f : Edge → Edge → Edge → ℝ}
    (pos : ∀ b ∈ a, 0 ≤ F b.1 b.2)
    (step : ∀ pre b c d post, a = pre ++ b::c::d::post →
      f b c d ≤ F b.1 b.2 + F c.1 c.2 + F d.1 d.2) :
    windows f a ≤ 3*tally a F := by
  have tail (t : List Edge) (h : ∀ b ∈ t, 0 ≤ F b.1 b.2) : tally t.tail F ≤ tally t F := by
    cases t with
    | nil => exact le_rfl
    | cons b t => simpa [tally] using h b (by simp)
  linarith [triple_sum pos step,tail a pos,tail a.tail
    (fun b hb => pos b (List.mem_of_mem_tail hb))]


theorem adjacent {pre post : List Edge} {b c : Edge}
    (q : Chain X K A B m s (pre ++ b::c::post)) : b.2 = c.1 := by
  induction pre generalizing A m s with
  | nil =>
    simp only [List.nil_append] at q
    cases q with
    | cons _ _ _ t => cases t <;> rfl
  | cons d pre ih =>
    rw [List.cons_append] at q
    have ne : pre ++ b::c::post ≠ [] := by simp
    generalize he : pre ++ b::c::post = u at q
    cases q with
    | single => exact (ne he).elim
    | cons _ _ _ t => rw [← he] at t; exact ih t

/-- A positive charge is witnessed by an admissible local replacement.
The new bin count may differ from three. -/
def Improves (X : Sample n) (K : ℕ) (p : ℝ) (a : List Edge)
    (f : Edge → Edge → Edge → ℝ) :=
  ∀ pre l x y r post, a = pre ++ (l,x)::(x,y)::(y,r)::post →
    0 < f (l,x) (x,y) (y,r) →
    ∃ k u, Seg X (cap X K) (gain X) l r k u ∧
      f (l,x) (x,y) (y,r) ≤ u - p*k - (Replace.three X l r x y - 3*p)

theorem local_bound {f : Edge → Edge → Edge → ℝ}
    (q : Chain X K A B m s a) (h : Improves X K p a f) :
    windows f a ≤ 3*tally a (cost X K p B) := by
  have pos : ∀ b ∈ a, 0 ≤ cost X K p B b.1 b.2 :=
    fun b hb => nonneg q hb
  apply triple_le pos
  rintro pre ⟨l,x⟩ ⟨x',y⟩ ⟨y',r⟩ post rfl
  have ex : x = x' := adjacent (pre:=pre) q
  have ey : y = y' := adjacent (pre:=pre ++ [(l,x)]) (b:=(x',y)) (c:=(y',r))
    (post:=post) (by simpa only [List.append_assoc,List.singleton_append] using q :
      Chain X K A B m s ((pre ++ [(l,x)]) ++ (x',y)::(y',r)::post))
  subst x' y'
  rcases le_or_gt (f (l,x) (x,y) (y,r)) 0 with hz|hz
  · exact hz.trans (add_nonneg (add_nonneg (pos (l,x) (by simp)) (pos (x,y) (by simp)))
      (pos (y,r) (by simp)))
  obtain ⟨k,u,z,hu⟩ := h pre l x y r post rfl hz
  have he := extend (p:=p) (after q (l:=y) (r:=r) (by simp)) z
  unfold Replace.three at hu
  simp only [cost]
  linarith

theorem overlap {b : ℕ} {L R : Fin b → ℝ} {q : Fin b → ℕ}
    {bins : Fin b → List Edge} {ε : ℝ} {f : Fin b → Edge → Edge → Edge → ℝ}
    (paths : ∀ i, Chain X K (L i) (R i) (q i) (tally (bins i) (gain X)) (bins i))
    (near : (menu X K L R).W p ≤
      (∑ i, tally (bins i) (gain X))-p*(↑(∑ i, q i : ℕ))+ε)
    (h : ∀ i, Improves X K p (bins i) (f i)) :
    ∑ i, windows (f i) (bins i) ≤ 3*ε := by
  apply le_trans (Finset.sum_le_sum (fun i _ => local_bound (paths i) (h i)))
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (total paths near) (by norm_num)


def improvesBy (X : Sample n) (K : ℕ) (p δ : ℝ) (b c d : Edge) :=
  ∃ k u, Seg X (cap X K) (gain X) b.1 d.2 k u ∧
    δ ≤ u - p*k - (Replace.three X b.1 d.2 c.1 c.2 - 3*p)

open scoped Classical in
def flag (X : Sample n) (K : ℕ) (p δ : ℝ) (b c d : Edge) : ℝ :=
  if improvesBy X K p δ b c d then 1 else 0

theorem weight (δ : ℝ) (f : Edge → Edge → Edge → ℝ) (t : List Edge) :
    windows (fun b c d => δ*f b c d) t = δ*windows f t := by
  induction t with
  | nil => simp [windows]
  | cons a t ih =>
    match t with
    | [] => simp [windows]
    | [_] => simp [windows]
    | b::c::u => simp only [windows,ih,mul_add]

theorem count {b : ℕ} {L R : Fin b → ℝ} {q : Fin b → ℕ}
    {bins : Fin b → List Edge} {ε δ : ℝ}
    (paths : ∀ i, Chain X K (L i) (R i) (q i) (tally (bins i) (gain X)) (bins i))
    (near : (menu X K L R).W p ≤
      (∑ i, tally (bins i) (gain X))-p*(↑(∑ i, q i : ℕ))+ε) (hd : 0 < δ) :
    ∑ i, windows (flag X K p δ) (bins i) ≤ 3*ε/δ := by
  rw [le_div_iff₀ hd,mul_comm,Finset.mul_sum]
  simp_rw [← weight]
  apply overlap paths near
  intro i pre l x y r post _ h
  simp only [flag] at h ⊢
  split at h <;> rename_i he
  · rw [ite_eq_left he]
    rw [mul_one]
    exact he
  · simp at h

theorem merge {δ : ℝ} (e : Bin X l r) (c : cap X K l r)
    (hi : Replace.three X l r x y + δ ≤ gain X l r + 2*p) :
    improvesBy X K p δ (l,x) (x,y) (y,r) := by
  refine ⟨1,_,.single e c,?_⟩
  simp only [Nat.cast_one]
  linarith

theorem trial {δ u v : ℝ} (a : Bin X l u) (b : Bin X u v) (d : Bin X v r)
    (hu : obs X u) (hv : obs X v) (c : cap X K l r)
    (hi : Replace.three X l r x y + δ ≤ Replace.three X l r u v) :
    improvesBy X K p δ (l,x) (x,y) (y,r) := by
  unfold cap at c
  rw [count_add X a.lt.le (b.lt.trans d.lt).le,count_add X b.lt.le d.lt.le] at c
  refine ⟨3,Replace.three X l r u v,.cons a (by simp only [cap]; omega) hu
    (.cons b (by simp only [cap]; omega) hv (.single d (by simp only [cap]; omega))),?_⟩
  simp only [Nat.cast_ofNat]
  linarith


theorem winner {f : Edge → Edge → Edge → ℝ}
    (q : Chain X K A B m s a) (opt : Bisect.Priced X K p A B m s)
    (h : Improves X K p a f) : windows f a ≤ 0 := by
  obtain ⟨k,u,z,eq⟩ := attained q.seg p
  have ht := local_bound q h
  rw [sum_eq q,eq] at ht
  linarith [opt _ _ z]

end Slack
end OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation.Width.Short
