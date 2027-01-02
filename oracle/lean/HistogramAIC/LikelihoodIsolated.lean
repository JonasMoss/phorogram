module
public import HistogramAIC.LikelihoodLongTransfer
import Mathlib.Tactic

/-! Low deviance among isolated short bins.
See oracle/notes/likelihood-count.md, "Concentration on the price mesh in Lean". -/
open Set Real Filter
open scoped Topology NNReal
noncomputable section
@[expose] public section
namespace OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation.Width.Short

open Rate PoissonGrid Broad

namespace Isolated

open Slack

variable {n K m k C : ℕ} {X : Sample n} {l r x y W A B s p : ℝ} {a : List Edge}

def isolated (n : ℕ) (b c d : Edge) :=
  2*n*longWidth n ≤ Rate.mass n b.1 b.2 ∧ Rate.mass n c.1 c.2 ≤ 2*n*longWidth n ∧
    2*n*longWidth n ≤ Rate.mass n d.1 d.2

open scoped Classical in
def low (X : Sample n) (C : ℕ) (b c d : Edge) : ℝ :=
  if isolated n b c d ∧ excess X c.1 c.2 < price n C then 1 else 0

structure Ready (X : Sample n) (W : ℝ) : Prop where
  size : Witness.Size n
  small : Strip.Small n (4*W) 4
  scan : Window X 0 1 (scanLevel n)
  available : Witness.Available X
  grid : Pair.Geometry n (Pair.joins n) (Pair.cell n W)

theorem member (q : Chain X K A B m s a) (h : (l,r) ∈ a) : cap X K l r := by
  induction q with
  | single _ c =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp h)
    exact c
  | cons _ c _ _ ih =>
    rcases List.mem_cons.mp h with he|ht
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      exact c
    exact ih ht

theorem room (g : Pair.Geometry n (Pair.joins n) (Pair.cell n W))
    (f : Bin X l x) (e : Bin X x y) (z : Bin X y r)
    (a : cap X (pathCap n W) l x) (b : cap X (pathCap n W) x y)
    (c : cap X (pathCap n W) y r) : cap X (pathCap n (4*W)) l r := by
  have hc : 3*pathCap n W ≤ pathCap n (4*W) := by
    unfold pathCap
    apply Nat.cast_le (α:=ℝ) |>.mp
    push_cast
    have eq : Pair.cell n (4*W) = 4*Pair.cell n W := by unfold Pair.cell; ring
    have he : 4*n*Pair.cell n (4*W) ≤ (Pair.trialCap n (Pair.cell n (4*W)):ℝ) := Nat.le_ceil _
    rw [eq] at he ⊢
    linarith [g.cap_bounds.2,g.many]
  unfold cap at *
  rw [count_add X f.lt.le (e.lt.trans z.lt).le,count_add X e.lt.le z.lt.le]
  omega

variable [NeZero n]

theorem lower (h : Ready X W) (hl : 0 ≤ l) (hr : r ≤ 1)
    (opt : Replace.Local X K l r x y) (hc : cap X K l r)
    (roomy : cap X (pathCap n (4*W)) l r)
    (short : Rate.mass n x y ≤ 2*n*longWidth n) (long : 2*n*longWidth n ≤ Rate.mass n y r) :
    price n 14 ≤ excess X x y + excess X l x + excess X y r + 1 := by
  obtain ⟨a,b,f,e,g,oa,ob,hu,hz⟩ := Witness.candidate h.size h.scan h.available hl hr
    opt.first opt.mid opt.last short long
  have reg : Strip.Region X l r (min x a) (max y b) (scanLevel n)
      (binCount X (min x a) (max y b)) :=
    ⟨h.scan,hl,hr,le_min opt.first.lt.le f.lt.le,max_le opt.last.lt.le g.lt.le,le_rfl⟩
  have ht := h.small.fee_le reg (by linarith [opt.mid.width,min_le_left x a,le_max_left y b]) hu roomy
  have cmp := reg.compare (min_le_left _ _) (le_max_left _ _) (min_le_right _ _) (le_max_right _ _)
    opt.first opt.mid opt.last f e g
  unfold cap at hc
  rw [count_add X f.lt.le (e.lt.trans g.lt).le,count_add X e.lt.le g.lt.le] at hc
  have test : Seg X (cap X K) (gain X) l r 3 (Replace.three X l r a b) :=
    .cons f (by unfold cap; omega) oa (.cons e (by unfold cap; omega) ob
      (.single g (by unfold cap; omega)))
  linarith [opt.best _ test]


omit [NeZero n] in
theorem sub_windows (f g : Edge → Edge → Edge → ℝ) (t : List Edge) :
    windows (fun b c d => f b c d - g b c d) t = windows f t - windows g t := by
  induction t with
  | nil => simp [windows]
  | cons a t ih =>
    match t with
    | [] => simp [windows]
    | [_] => simp [windows]
    | b::c::u => simp only [windows,ih]; ring

omit [NeZero n] in
theorem bad_nonneg (X : Sample n) (x y : ℝ) : 0 ≤ LongGrid.bad X x y := by
  unfold LongGrid.bad
  split <;> norm_num

theorem bound (h : Ready X W) (hC : 221200 ≤ C)
    (hl : 0 ≤ A) (hr : B ≤ 1) (q : Chain X (pathCap n W) A B m s a)
    (loss : Edge → Edge → Edge → ℝ) (pos : ∀ b c d, 0 ≤ loss b c d)
    (best : ∀ pre l x y r post, a = pre ++ (l,x)::(x,y)::(y,r)::post →
      loss (l,x) (x,y) (y,r) < 1 → ∃ K, Replace.Local X K l r x y ∧ cap X K l r) :
    windows (low X C) a ≤ windows loss a + 3*tally a (LongGrid.bad X) := by
  rw [add_comm,← sub_le_iff_le_add,← sub_windows]
  apply triple_le (fun b _ => bad_nonneg X b.1 b.2)
  rintro pre ⟨l,x⟩ ⟨x',y⟩ ⟨y',r⟩ post eq
  subst a
  have ex : x = x' := adjacent (pre:=pre) q
  have ey : y = y' := adjacent (pre:=pre ++ [(l,x)]) (b:=(x',y)) (c:=(y',r))
    (post:=post) (by simpa only [List.append_assoc,List.singleton_append] using q :
      Chain X (pathCap n W) A B m s ((pre ++ [(l,x)]) ++ (x',y)::(y',r)::post))
  subst x' y'
  simp only [low]
  have h₁ := bad_nonneg X l x
  have h₂ := bad_nonneg X x y
  have h₃ := bad_nonneg X y r
  have hz := pos (l,x) (x,y) (y,r)
  split
  case isFalse => linarith
  rename_i test
  by_cases hh : loss (l,x) (x,y) (y,r) < 1
  case neg => linarith
  obtain ⟨K,opt,hc⟩ := best pre l x y r post rfl hh
  have hm := room h.grid opt.first opt.mid opt.last
    (member q (by simp)) (member q (by simp)) (member q (by simp))
  obtain ⟨⟨left,short,right⟩,small⟩ := test
  have he := lower h (hl.trans (Retain.inside q (l:=l) (r:=x) (by simp)).1)
    ((Retain.inside q (l:=y) (r:=r) (by simp)).2.2.trans hr) opt hc hm short right
  have ha : 2304*LongGrid.level n < excess X l x ∨ 2304*LongGrid.level n < excess X y r := by
    by_contra! no
    have hu : (221200:ℝ) ≤ C := by exact_mod_cast hC
    have ht := h.size.loglog
    unfold price at he small
    unfold LongGrid.level at no
    push_cast at he
    linarith [mul_le_mul_of_nonneg_right hu (by linarith : 0 ≤ log (log n))]
  rcases ha with ha|ha
  · have hb : LongGrid.bad X l x = 1 := ite_eq_left ⟨left,ha⟩
    linarith
  · have hb : LongGrid.bad X y r = 1 := ite_eq_left ⟨right,ha⟩
    linarith


omit [NeZero n] in
theorem zero (a : List Edge) : windows (fun _ _ _ => 0) a = 0 := by
  induction a with
  | nil => simp [windows]
  | cons b a ih =>
    match a with
    | [] => simp [windows]
    | [_] => simp [windows]
    | c::d::u => simp only [windows,ih,add_zero]

open scoped Classical in
def lost (X : Sample n) (k : ℕ) (b c d : Edge) : ℝ :=
  if Retain.clean k X b c d then 0 else 1

theorem lost_eq (a : List Edge) :
    windows (lost X k) a = Retain.damage k X a := by
  induction a with
  | nil => simp [windows,Retain.damage]
  | cons b a ih =>
    match a with
    | [] => simp [windows,Retain.damage]
    | [_] => simp [windows,Retain.damage]
    | c::d::u => rw [windows,Retain.damage,ih]; rfl

theorem retained (h : Ready X W) (hC : 221200 ≤ C)
    (hl : 0 ≤ A) (hr : B ≤ 1) (q : Chain X (pathCap n W) A B m s a)
    (hv : Valid (mle n k X) X) :
    windows (low X C) a ≤ Retain.damage k X a + 3*tally a (LongGrid.bad X) := by
  rw [← lost_eq]
  apply bound h hC hl hr q _ (by intros; unfold lost; split <;> norm_num)
  intro pre l x y r post _ ht
  unfold lost at ht
  split at ht
  · rename_i he
    exact ⟨n,Retain.local_best hv he.1 he.2.1 he.2.2,Retain.full_cap X _ _⟩
  exact (lt_irrefl _ ht).elim

theorem winner (h : Ready X W) (hC : 221200 ≤ C)
    (hl : 0 ≤ A) (hr : B ≤ 1) (q : Chain X (pathCap n W) A B m s a)
    (hw : 600 ≤ W) (hp : 8000000*p ≤ W^3*Pair.center n)
    (opt : Bisect.Priced X (pathCap n W) p A B m s) :
    windows (low X C) a ≤ 3*tally a (LongGrid.bad X) := by
  rw [← zero_add (3*tally _ _),← zero a]
  apply bound h hC hl hr q _ (by intros; exact le_rfl)
  intro pre l x y r post eq _
  subst a
  have best : Replace.Best X (pathCap n W) A B m s :=
    fun t z => by linarith [opt m t z]
  have hc : 8*n*Pair.cell n W ≤ (pathCap n W:ℝ) := by
    unfold pathCap
    push_cast
    linarith [h.grid.cap_bounds.1]
  obtain ⟨ha,e,hb⟩ := Retain.inside q (l:=x) (r:=y) (by simp)
  have w : Window X A B (scanLevel n) :=
    ⟨hl,hr,by linarith [e.width],h.scan.level,
      fun u v hu hv => h.scan.scan u v (hl.trans hu) (hv.trans hr)⟩
  exact ⟨_,(Replace.extract q best).2.2,
    Bisect.triple_cap w h.size.base.level.1 (Bisect.price_range hw h.size.base hp)
      h.grid.pos h.grid.dense.le hc q opt⟩


structure Control (X : Sample n) (W : ℝ) : Prop extends Ready X W where
  fine : LongGrid.Fine n
  hits : LongGrid.hits n W X ≤ scale n/(log n)^10

variable {j : ℕ} {q : Fin (j+1) → ℕ} {u : Fin (j+1) → ℝ} {bins : Fin (j+1) → List Edge}

theorem Control.long (h : Control X W)
    (paths : ∀ i, Chain X (pathCap n W) (start i) (stop i) (q i) (u i) (bins i)) :
    ∑ i, tally (bins i) (LongGrid.bad X) ≤ scale n/(log n)^10 :=
  (Finset.sum_le_sum (fun i _ => LongGrid.path_bound h.fine h.scan
    ((equal_blocks j).1.lo i) ((equal_blocks j).1.hi i) (paths i))).trans
      (LongGrid.across.trans h.hits)

theorem Control.fitted (h : Control X W) (hC : 221200 ≤ C)
    (paths : ∀ i, Chain X (pathCap n W) (start i) (stop i) (q i) (u i) (bins i))
    (hv : Valid (mle n k X) X)
    (damage : ∑ i, Retain.damage k X (bins i) ≤ 12*j) :
    ∑ i, windows (low X C) (bins i) ≤ 12*j + 3*(scale n/(log n)^10) := by
  apply le_trans (Finset.sum_le_sum (fun i _ => retained h.toReady hC
    ((equal_blocks j).1.lo i) ((equal_blocks j).1.hi i) (paths i) hv))
  rw [Finset.sum_add_distrib,← Finset.mul_sum]
  exact add_le_add damage (mul_le_mul_of_nonneg_left (h.long paths) (by norm_num))

theorem Control.priced (h : Control X W) (hC : 221200 ≤ C)
    (paths : ∀ i, Chain X (pathCap n W) (start i) (stop i) (q i) (u i) (bins i))
    (hw : 600 ≤ W) (hp : 8000000*p ≤ W^3*Pair.center n)
    (opt : ∀ i, Bisect.Priced X (pathCap n W) p (start i) (stop i) (q i) (u i)) :
    ∑ i, windows (low X C) (bins i) ≤ 3*(scale n/(log n)^10) := by
  apply le_trans (Finset.sum_le_sum (fun i _ => winner h.toReady hC
    ((equal_blocks j).1.lo i) ((equal_blocks j).1.hi i) (paths i) hw hp (opt i)))
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (h.long paths) (by norm_num)

open MeasureTheory

theorem event (hw : 1 ≤ W) : ∀ᶠ n : ℕ in atTop,
    ∃ F : Set (Sample n), MeasurableSet F ∧ (iid n).real F ≤ 2/(log n)^4 ∧
      ∀ [NeZero n], ∀ X ∉ F, Pair.Ready X W → Control X W := by
  filter_upwards [Witness.scheduled,Witness.event,LongGrid.event hw,LongGrid.fine,
    Strip.small (by linarith : 1 ≤ 4*W) 4] with n hs he hg hf ht
  obtain ⟨E,hE,pe,ae⟩ := he
  obtain ⟨G,hG,pg,ag⟩ := hg
  refine ⟨E ∪ G,hE.union hG,?_,?_⟩
  · have hn := hs.base.pos
    have hl := log_pos hs.base.sample
    have hu : 1/(n:ℝ)^4 ≤ 1/(log n)^4 := by
      gcongr
      linarith [log_le_sub_one_of_pos hn]
    rw [show (2:ℝ) = 1+1 by norm_num,add_div]
    exact (measureReal_union_le _ _).trans (add_le_add (pe.trans hu) pg)
  intro inst X hx r
  have w := Blocks.global_scan hs.base r
  exact ⟨⟨hs,ht,w,ae X (fun he => hx (.inl he)) r.2.regular w,r.1⟩,hf,
    ag X (fun hg => hx (.inr hg))⟩

end Isolated
end OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation.Width.Short
