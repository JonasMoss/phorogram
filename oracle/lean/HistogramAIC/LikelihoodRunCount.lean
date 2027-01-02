module
public import HistogramAIC.LikelihoodRunMerge
import Mathlib.Tactic

/-! Counting adjacent short bins including incomplete boundary runs.
See oracle/notes/likelihood-count.md, "Concentration on the price mesh in Lean". -/
open Set Real Filter
open scoped Topology NNReal
noncomputable section
@[expose] public section
namespace OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation.Width.Short

open Rate PoissonGrid Broad

namespace Run
open Slack
variable {n K m q : ℕ} {X : Sample n} {A B l r s p δ W : ℝ} {a : List Edge}

open scoped Classical

def first (n : ℕ) : List Edge → Prop
  | b::c::_ => short n b ∧ short n c
  | _ => False

def links (n : ℕ) : List Edge → ℝ
  | [] => 0
  | b::t => (if first n (b::t) then 1 else 0) + links n t

theorem step (b : Edge) (t : List Edge) :
    windows (Adjacent.begins n) (b::t) =
      (if ¬short n b ∧ first n t then 1 else 0) + windows (Adjacent.begins n) t := by
  match t with
  | [] => simp [windows,first]
  | [_] => simp [windows,first]
  | c::d::t => simp only [windows,Adjacent.begins,first,short,not_lt]

def Paid (n m : ℕ) (F : ℝ → ℝ → ℝ) (a : List Edge) :=
  ∀ pre u post, a = pre ++ u ++ post → u.length = m →
    (∀ b ∈ u, short n b) → 1 ≤ tally u F

variable {F : ℝ → ℝ → ℝ}

theorem parts (hm : 0 < m) (pos : ∀ b ∈ a, 0 ≤ F b.1 b.2) (paid : Paid n m F a) :
    ∃ u v : List Edge, a = u ++ v ∧ u.length < m ∧ (∀ b ∈ u, short n b) ∧
      (u ≠ [] → first n a) ∧
      links n a ≤ m * (windows (Adjacent.begins n) a + tally v F) + u.length := by
  induction a with
  | nil => exact ⟨[],[],rfl,hm,by simp,by simp,by simp [links,windows,tally]⟩
  | cons b t ih =>
    obtain ⟨u,v,eq,hu,hs,hf,le⟩ := ih (fun c hc => pos _ (List.mem_cons_of_mem _ hc))
      (fun pre z post e => paid (b::pre) z post (by simp [e]))
    have hb := pos b (by simp)
    have ht : tally (b::t) F = F b.1 b.2 + (tally u F + tally v F) := by
      simp [eq,tally]
    have hv : 0 ≤ tally u F := by
      apply List.sum_nonneg
      intro z hz
      obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hz
      exact pos c (by simp [eq,hc])
    by_cases h : first n (b::t)
    · have hshort : short n b := by cases t <;> simp [first] at h; exact h.1
      have hnew : ∀ c ∈ b::u, short n c := by rw [List.forall_mem_cons]; exact ⟨hshort,hs⟩
      rw [links,ite_eq_left h,step,ite_eq_right (by simp [hshort])]
      by_cases full : (b::u).length = m
      · have hz := paid [] (b::u) v (by simp [eq]) full hnew
        rw [show tally (b::u) F = F b.1 b.2 + tally u F by simp [tally]] at hz
        refine ⟨[],b::t,rfl,hm,by simp,by simp,?_⟩
        have he : (u.length:ℝ)+1 = m := by exact_mod_cast full
        rw [ht]
        simp only [List.length_nil,Nat.cast_zero]
        linarith [mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg (α:=ℝ) m)]
      refine ⟨b::u,v,by simp [eq],by simp at full ⊢; omega,hnew,fun _ => h,?_⟩
      simp only [List.length_cons,Nat.cast_add,Nat.cast_one]
      linarith
    refine ⟨[],b::t,rfl,hm,by simp,by simp,?_⟩
    rw [links,ite_eq_right h,step,ht]
    simp only [List.length_nil,Nat.cast_zero]
    have hx := mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) (add_nonneg hb hv)
    by_cases he : u = []
    · simp [he] at le
      split <;> linarith [Nat.cast_nonneg (α:=ℝ) m, mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) hb]
    have hy := hf he
    have hz : ¬short n b := by
      intro hn
      apply h
      match t with
      | [] => simp [first] at hy
      | [_] => simp [first] at hy
      | c::d::t => exact ⟨hn,hy.1⟩
    rw [ite_eq_left ⟨hz,hy⟩]
    linarith [show (u.length:ℝ) < m by exact_mod_cast hu]


theorem count (hm : 0 < m) (pos : ∀ b ∈ a, 0 ≤ F b.1 b.2) (paid : Paid n m F a) :
    links n a ≤ m * (windows (Adjacent.begins n) a + tally a F + 1) := by
  obtain ⟨u,v,eq,hu,_,_,le⟩ := parts hm pos paid
  have hv : 0 ≤ tally u F := by
    apply List.sum_nonneg
    intro z hz
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hz
    exact pos c (by simp [eq,hc])
  rw [show tally a F = tally u F + tally v F by simp [eq,tally]]
  linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) hv,
    show (u.length:ℝ) < m by exact_mod_cast hu]

variable {k : ℕ} {b : Edge} {t pre post : List Edge}

theorem initial (path : Chain X K A B k s (b::t ++ post)) :
    ∃ r v, r ≤ B ∧ suffix X K B r ∧ Chain X K A r (t.length+1) v (b::t) := by
  induction t generalizing b A k s with
  | nil =>
    cases post
    · cases path with
      | cons _ _ _ tail => cases tail
      | single e c => exact ⟨_,_,le_rfl,.inl rfl,.single e c⟩
    · cases path with
      | cons e c cut tail => exact ⟨_,_,tail.lt.le,.inr ⟨cut,_,_,tail.seg⟩,.single e c⟩
  | cons d t ih =>
    cases path with
    | cons e c cut tail =>
      obtain ⟨r,v,hr,hf,z⟩ := ih tail
      exact ⟨r,_,hr,hf,.cons e c cut z⟩

theorem extract (path : Chain X K A B k s (pre ++ (b::t) ++ post)) :
    ∃ l r v, A ≤ l ∧ r ≤ B ∧ suffix X K B r ∧ Chain X K l r (t.length+1) v (b::t) := by
  induction pre generalizing A k s with
  | nil =>
    rw [List.nil_append] at path
    obtain ⟨r,v,hr,hf,z⟩ := initial path
    exact ⟨_,r,v,le_rfl,hr,hf,z⟩
  | cons d pre ih =>
    cases pre <;> cases path with
    | cons e c cut tail =>
      obtain ⟨l,r,v,hl,hr,hf,z⟩ := ih tail
      exact ⟨l,r,v,e.lt.le.trans hl,hr,hf,z⟩


theorem plus (a : List Edge) (F G : ℝ → ℝ → ℝ) :
    tally a (fun x y => F x y + G x y) = tally a F + tally a G := by
  induction a with
  | nil => simp [tally]
  | cons b t ih =>
    simp only [tally,List.map_cons,List.sum_cons] at ih ⊢
    linarith

theorem path [NeZero n] (hm : 0 < m) (he : m = 2*q) (u : Ready n m W)
    (h : Adjacent.Sparse X) (w : Window X 0 1 (scanLevel n)) (hl : 0 ≤ A) (hr : B ≤ 1)
    (z : Chain X (pathCap n W) A B k s a)
    (margin : m * Pair.price n + m/6 + 1 ≤ (m-1:ℝ)*p) :
    links n a ≤ m * (windows (Adjacent.begins n) a + tally a (Adjacent.fee X) +
      tally a (Slack.cost X (pathCap n W) p B) + 1) := by
  let G := Slack.cost X (pathCap n W) p B
  have hf : ∀ b ∈ a, 0 ≤ Adjacent.fee X b.1 b.2 := by
    rintro ⟨x,y⟩ hb
    obtain ⟨_,e,hy⟩ := Retain.inside z hb
    exact Adjacent.nonneg h e.lt.le (hy.trans hr)
  have hg : ∀ b ∈ a, 0 ≤ G b.1 b.2 := by
    rintro ⟨x,y⟩ hb
    exact Slack.nonneg z hb
  rw [add_assoc (windows _ _) (tally _ _) _,← plus]
  apply count (F:=fun x y => Adjacent.fee X x y + G x y) hm (fun b hb => add_nonneg (hf b hb) (hg b hb))
  intro pre u' post eq len hs
  cases u' with
  | nil => simp at len; omega
  | cons b t =>
    subst a
    obtain ⟨l,r,v,ha,hb,suf,t'⟩ := extract (pre:=pre) z
    rw [List.length_cons] at len
    rw [len] at t'
    have bound (F : ℝ → ℝ → ℝ) (hp : ∀ d ∈ pre ++ b::t ++ post, 0 ≤ F d.1 d.2) :
        0 ≤ tally (b::t) F := by
      apply List.sum_nonneg
      intro x hx
      obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hx
      exact hp d (List.mem_append_left _ (List.mem_append_right _ hd))
    rw [plus]
    rcases pay u h w (hl.trans ha) (hb.trans hr) t' he hs suf margin with h₁|h₂
    · exact le_add_of_le_of_nonneg h₁ (bound _ hg)
    exact le_add_of_nonneg_of_le (bound _ hf) h₂


variable {x y : ℝ}

theorem three (z : Chain X K A B k s (pre ++ (l,x)::(x,y)::(y,r)::post)) :
    A ≤ l ∧ r ≤ B ∧ Chain X K l r 3 (Replace.three X l r x y) [(l,x),(x,y),(y,r)] := by
  obtain ⟨_,_,_,ha,hb,_,t⟩ := extract (pre:=pre) (b:=(l,x)) (t:=[(x,y),(y,r)]) (post:=post)
    (by simpa only [List.append_assoc,List.cons_append,List.nil_append] using z :
      Chain X K A B k s (pre ++ [(l,x),(x,y),(y,r)] ++ post))
  cases t with
  | cons e c cut tail =>
    cases tail with
    | cons f d cut' tail' =>
      cases tail' with
      | single g h => exact ⟨ha,hb,.cons e c cut (.cons f d cut' (.single g h))⟩
      | cons _ _ _ last => cases last

theorem cap_of_flag [NeZero n] (h : Isolated.Ready X W)
    (hw : 600 ≤ W) (hp : 8000000*(p+1) ≤ W^3*Pair.center n)
    (hl : 0 ≤ A) (hr : B ≤ 1)
    (z : Chain X (pathCap n W) A B k s (pre ++ (l,x)::(x,y)::(y,r)::post))
    (no : ¬ improvesBy X (pathCap n W) p 1 (l,x) (x,y) (y,r)) :
    cap X (pathCap n W) l r := by
  obtain ⟨ha,hb,t⟩ := three z
  let J := max (scanLevel n) (p+1)
  have w := h.scan
  have big : Window X 0 1 J :=
    ⟨w.left,w.right,w.wide,w.level.trans (le_max_left _ _),
      fun a b ha hb hab => (w.scan a b ha hb hab).trans (le_max_left _ _)⟩
  have hJ : 1 ≤ J := h.size.base.level.1.trans (le_max_left _ _)
  have hs := Bisect.one_extra big hJ (le_max_right _ (p+1)) (hl.trans ha) (hb.trans hr) t
    (by
      intro u q
      by_contra! hu
      apply no
      exact ⟨_,_,q,by push_cast; linarith⟩)
  let d := Pair.cell n W
  have hd := h.grid.pos
  have hn : 0 < (n:ℝ) := h.size.base.pos
  have hz : 8000000*J ≤ n*d^3 := Bisect.price_range hw h.size.base hp
  have small (b : Edge) (hmem : b ∈ [(l,x),(x,y),(y,r)]) : b.2-b.1 < d/2 := by
    by_contra! he
    have hu := pow_le_pow_left₀ (by unfold d; positivity : 0 ≤ d/2) he 3
    linarith [hs b hmem,mul_le_mul_of_nonneg_left hu hn.le]
  have ht : r-l ≤ 3*d/2 := by
    have f : x-l < d/2 := small (l,x) (by simp)
    have g : y-x < d/2 := small (x,y) (by simp)
    have i : r-y < d/2 := small (y,r) (by simp)
    linarith
  obtain ⟨_,e,hx⟩ := Retain.inside t (l:=l) (r:=x) (by simp)
  have hu := w.upper (hl.trans ha) (hb.trans hr) (by linarith [e.width])
  unfold cap
  apply Nat.cast_le (α:=ℝ) |>.mp
  unfold pathCap
  push_cast
  unfold d at ht
  linarith [mul_le_mul_of_nonneg_left ht hn.le,mul_pos hn hd,h.grid.dense,h.grid.cap_bounds.1]


variable {V M γ : ℝ}

theorem bound [NeZero n] (hm : 0 < m) (he : m = 2*q) (u : Ready n m W)
    (h : Adjacent.Sparse X) (g : Isolated.Ready X W) (small : Strip.Small n W 8)
    (hV : 1 ≤ V) (hW : 20000*V ≤ W) (hp : p ∈ MergePrice.mesh n V W M γ)
    (startMargin : 2304*LongGrid.level n + 2*Pair.price n + 1 + 1 ≤ 2*p)
    (margin : m * Pair.price n + m/6 + 1 ≤ (m-1:ℝ)*p)
    (hl : 0 ≤ A) (hr : B ≤ 1) (z : Chain X (pathCap n W) A B k s a) :
    links n a ≤ m * (3*tally a (LongGrid.bad X) + 4*tally a (Adjacent.fee X) +
      4*tally a (Slack.cost X (pathCap n W) p B) + 1) := by
  have hprice : 8000000*(p+1) ≤ W^3*Pair.center n := by
    have hu : p ≤ 400000*V^3*Pair.center n := (Finset.mem_filter.mp hp).2
    have hx : 1 ≤ Pair.center n := by unfold Pair.center; linarith [g.size.base.logLarge]
    have hv := one_le_pow₀ hV (n:=3)
    have hh := pow_le_pow_left₀ (by linarith : 0 ≤ 20000*V) hW 3
    linarith [mul_le_mul_of_nonneg_right hh (by linarith : 0 ≤ Pair.center n),
      one_le_mul_of_one_le_of_one_le hv hx]
  let f := flag X (pathCap n W) p 1
  have pos : ∀ b c d, 0 ≤ f b c d := by
    intros
    unfold f flag
    split <;> norm_num
  have ht := Adjacent.starts h small g.scan startMargin hl hr z f pos (by
    intro pre l x y r post eq hf
    subst a
    have no : ¬ improvesBy X (pathCap n W) p 1 (l,x) (x,y) (y,r) := by
      intro yes
      simp [f,flag,yes] at hf
    exact ⟨cap_of_flag g (by linarith) hprice hl hr z no,no⟩)
  have hf : windows f a ≤ 3*tally a (Slack.cost X (pathCap n W) p B) := by
    apply local_bound z
    intro pre l x y r post eq hh
    unfold f flag at hh ⊢
    split at hh <;> rename_i test
    · rw [ite_eq_left test]
      exact test
    simp at hh
  unfold Adjacent.bill at ht
  rw [plus] at ht
  apply (path hm he u h g.scan hl hr z margin).trans
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)


open MeasureTheory

theorem uniform (hV : 1 ≤ V) (hW : 20000*V ≤ W) (hM : 0 < M) (hg : 0 < γ) :
    ∃ m : ℕ, 0 < m ∧ ∀ᶠ n : ℕ in atTop,
      ∃ F : Set (Sample n), MeasurableSet F ∧ (iid n).real F ≤ 3/(log n)^4 ∧
        ∀ [NeZero n], ∀ X ∉ F, Pair.Ready X W →
          ∀ p ∈ MergePrice.mesh n V W M γ, ∀ (j : ℕ) (k : Fin (j+1) → ℕ)
            (bins : Fin (j+1) → List Edge) (ε : ℝ),
          (∀ i, Chain X (pathCap n W) (start i) (stop i) (k i)
            (tally (bins i) (gain X)) (bins i)) →
          (menu X (pathCap n W) (start (m:=j)) stop).W p ≤
            (∑ i, tally (bins i) (gain X))-p*(↑(∑ i, k i : ℕ))+ε →
          ∑ i, links n (bins i) ≤ m * (3*(scale n/(log n)^10) +
            4*(scale n/log n) + 9*((j:ℝ)+1) + 4*ε) := by
  have hw : 1 ≤ W := by linarith
  obtain ⟨q,hq,hs⟩ := schedule (V:=V) hM hg hw
  refine ⟨2*q,by omega,?_⟩
  filter_upwards [sizes,hs,Adjacent.uniform,Isolated.event hw] with n hn hu ha hi
  obtain ⟨E,hE,pe,ae⟩ := ha
  obtain ⟨G,hG,pg,ag⟩ := hi
  refine ⟨E ∪ G,hE.union hG,?_,?_⟩
  · have hl := log_pos hn.sample
    have he : 1/(n:ℝ)^4 ≤ 1/(log n)^4 := by
      gcongr
      linarith [log_le_sub_one_of_pos hn.pos]
    rw [show (3:ℝ) = 1+2 by norm_num,add_div]
    exact (measureReal_union_le _ _).trans (add_le_add (pe.trans he) pg)
  intro inst X hx ready p hp j k bins ε paths near
  obtain ⟨h,fees⟩ := ae X (fun a => hx (.inl a))
  have g := ag X (fun a => hx (.inr a)) ready
  obtain ⟨u,small,hm⟩ := hu
  obtain ⟨st,run⟩ := hm p hp
  have r : (↑(2*q:ℕ):ℝ)*Pair.price n + (↑(2*q:ℕ):ℝ)/6 + 1 ≤
      ((↑(2*q:ℕ):ℝ)-1)*p := by push_cast; exact run
  have grid := (equal_blocks j).1
  apply le_trans (Finset.sum_le_sum (fun i _ =>
    bound (q:=q) (by omega) rfl u h g.toReady small hV hW hp st r
      (grid.lo i) (grid.hi i) (paths i)))
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  linarith [fees j _ k _ bins paths,g.long paths,Slack.total paths near]


/-- Reduce any bounded short-bin charge to its isolated triples. -/
theorem reduce {f : Edge → Edge → Edge → ℝ}
    (small : ∀ b ∈ a, F b.1 b.2 ≤ 1)
    (long : ∀ b ∈ a, ¬ short n b → F b.1 b.2 ≤ 0)
    (pos : ∀ b c d, 0 ≤ f b c d)
    (iso : ∀ b c d, c ∈ a → Isolated.isolated n b c d → F c.1 c.2 ≤ f b c d) :
    tally a F ≤ windows f a + 2*links n a + 2 := by
  have aux : tally a.tail F ≤ windows f a + links n a + links n a.tail + 1 := by
    induction a with
    | nil => simp [tally,windows,links]
    | cons b t ih =>
      have u := ih (fun c hc => small c (List.mem_cons_of_mem _ hc))
        (fun c hc => long c (List.mem_cons_of_mem _ hc))
        (fun x c d hc => iso x c d (List.mem_cons_of_mem _ hc))
      match t with
      | [] => simp [tally,windows,links,first]
      | [c] =>
        have hc := small c (by simp)
        simp [tally,windows,links,first]
        by_cases h : short n b ∧ short n c <;> simp [h] <;> linarith
      | c::d::t =>
        have hc : c ∈ b::c::d::t := by simp
        have v : F c.1 c.2 ≤ f b c d + (if first n (b::c::d::t) then 1 else 0) +
            (if first n (c::d::t) then 1 else 0) := by
          have hp := pos b c d
          have he := small c hc
          split
          · split <;> linarith
          rename_i h1
          split
          · linarith
          rename_i h2
          by_cases h : short n c
          · have hb : ¬ short n b := fun e => h1 ⟨e,h⟩
            have hd : ¬ short n d := fun e => h2 ⟨h,e⟩
            simpa using iso b c d hc ⟨le_of_not_gt hb,le_of_lt h,le_of_not_gt hd⟩
          linarith [long c hc h]
        simp only [List.tail_cons,tally,List.map_cons,List.sum_cons] at u ⊢
        rw [windows,links]
        rw [links] at u ⊢
        linarith
  cases a with
  | nil => simp [tally,windows,links]
  | cons b t =>
    have h := small b (by simp)
    simp only [List.tail_cons,tally,List.map_cons,List.sum_cons] at aux ⊢
    rw [links] at aux ⊢
    split <;> split at aux <;> first | contradiction | linarith

end Run
end OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation.Width.Short
