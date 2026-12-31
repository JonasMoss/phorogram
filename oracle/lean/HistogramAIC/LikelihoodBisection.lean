module
public import HistogramAIC.LikelihoodFlanks
import Mathlib.Tactic

/-! Profitable splits of long bins.
See oracle/notes/likelihood-count.md, "Concentration on the price mesh in Lean". -/
open Set Real Filter
open scoped Topology NNReal
noncomputable section
@[expose] public section
namespace OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation.Width.Short


open Rate PoissonGrid Broad

namespace Bisect

variable {n K : ℕ} {X : Sample n} {l r x y u d J k z p A B : ℝ}

theorem precision (hd : 0 < d) (hu : d ≤ 1) (hJ : 1 ≤ J)
    (big : 1000000*J ≤ n*d^3) (hk : 0 ≤ k) (hc : k ≤ 4*n*d) :
    2*√J*√k + J ≤ (n:ℝ)*d^2/100 := by
  have hj : 0 ≤ J := by linarith
  have he := sq_nonneg (1000*√J-d*√k)
  rw [sub_sq,mul_pow,mul_pow,sq_sqrt hj,sq_sqrt hk] at he
  apply le_of_mul_le_mul_left _ hd
  linarith [mul_le_mul_of_nonneg_left hc (sq_nonneg d),
    mul_le_mul_of_nonneg_right hu hj]

theorem trial_eq (e : Bin X l r) (hg : 0 < z) :
    Trade.val X l r - Trade.trial X l r z =
      dev (binCount X l r) (n*(r-l)*z) := by
  have hn : 0 < (n:ℝ) := by obtain ⟨i,_⟩ := e.occ; exact_mod_cast i.pos
  have hk : 0 < (binCount X l r:ℝ) := by exact_mod_cast (show 0 < binCount X l r from e.count)
  have hw := sub_pos.mpr e.lt
  have he : (binCount X l r:ℝ)/(n*(r-l)*z) = Trade.ht X l r/z := by
    unfold Trade.ht; field_simp
  have hm : n*(r-l)*Trade.ht X l r = binCount X l r := by unfold Trade.ht; field_simp
  have hh : 0 < Trade.ht X l r := by unfold Trade.ht; positivity
  unfold Trade.val Trade.trial dev
  rw [hm,he,log_div hh.ne' hg.ne']
  ring

theorem room (hd : 0 < d) (hu : d ≤ 1)
    (big : 1000000*J ≤ n*d^3) : 1000000*J ≤ (n:ℝ)*d := by
  exact big.trans (mul_le_mul_of_nonneg_left (pow_le_of_le_one hd.le hu
    (by decide : (3:ℕ) ≠ 0)) (Nat.cast_nonneg _))

variable [NeZero n]

theorem filled (w : Window X A B J) (hJ : 1 ≤ J)
    (hl : A ≤ l) (hr : r ≤ B) (wide : 4*J ≤ n*(r-l)) : Bin X l r := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have hw : 1/(n:ℝ) ≤ r-l := (div_le_iff₀ hn).mpr (by linarith)
  refine ⟨hw,?_⟩
  by_contra! he
  have hc : binCount X l r = 0 := by simp [binCount,he]
  have hb := w.basic hl hr hw
  rw [hc] at hb
  simp only [Nat.cast_zero,Real.sqrt_zero,mul_zero,zero_add,zero_sub,abs_neg] at hb
  have hp : l < r := by linarith [show 0 < 1/(n:ℝ) by positivity]
  have ha : (r-l)/2 ≤ cdf r-cdf l := by unfold cdf; nlinarith [w.left]
  have hm := (le_abs_self _).trans hb
  unfold Rate.mass at hm
  linarith [mul_le_mul_of_nonneg_left ha hn.le]



theorem profit (w : Window X A B J) (hJ : 1 ≤ J) (hl : A ≤ l) (hr : r ≤ B)
    (e : Bin X l r) (big : 1000000*J ≤ n*(r-l)^3)
    (f : Bin X l u) (g : Bin X u r)
    (left : (r-l)/3 ≤ u-l) (right : (r-l)/3 ≤ r-u) :
    gain X l r + J < gain X l u + gain X u r := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have ha := w.left.trans hl
  have hb := hr.trans w.right
  have hd := sub_pos.mpr e.lt
  have hu : r-l ≤ 1 := by linarith
  have hw := room hd hu big
  have H : (binCount X l r:ℝ) ≤ 4*n*(r-l) := by linarith [w.upper hl hr e.width]
  have F : (binCount X l u:ℝ) ≤ 4*n*(r-l) := by
    rw [count_add X f.lt.le g.lt.le,Nat.cast_add] at H
    linarith [Nat.cast_nonneg (α:=ℝ) (binCount X u r)]
  have h₀ := precision hd hu hJ big (Nat.cast_nonneg _) H
  have h₁ := precision hd hu hJ big (Nat.cast_nonneg _) F
  have hfull := (abs_le.mp ((w.basic hl hr e.width).trans h₀)).1
  have hpart := (abs_le.mp ((w.basic hl (g.lt.le.trans hr) f.width).trans h₁)).2
  let z := Trade.ht X l r
  have hm : n*(r-l)*z = binCount X l r := by unfold z Trade.ht; field_simp
  have hz : 0 < z := by
    have hk : 0 < (binCount X l r:ℝ) := by exact_mod_cast (show 0 < binCount X l r from e.count)
    unfold z Trade.ht
    positivity
  have low : density ((l+r)/2)-(r-l)/100 ≤ z := by
    apply le_of_mul_le_mul_left _ (mul_pos hn hd)
    unfold Rate.mass cdf at hfull
    unfold density
    linarith
  have high : J < dev (binCount X l u) (n*(u-l)*z) := by
    by_contra! hs
    have h₂ := (abs_le.mp ((dev_error (Nat.cast_nonneg _)
      (mul_pos (mul_pos hn (sub_pos.mpr f.lt)) hz) le_rfl w.level hs).trans h₁)).1
    have he : (r-l)/8 ≤ z-density ((l+u)/2) := by unfold density at *; linarith
    have hp := mul_le_mul left he (by positivity) (sub_nonneg.mpr f.lt.le)
    have hq := mul_le_mul_of_nonneg_left hp hn.le
    have ht := mul_pos hn (sq_pos_of_pos hd)
    unfold Rate.mass cdf at hpart
    unfold density at hq
    linarith
  have hg := Replace.trial_opt g hz
  rw [gain,gain,gain,ite_eq_left ⟨ha,hb⟩,ite_eq_left ⟨ha,g.lt.le.trans hb⟩,
    ite_eq_left ⟨ha.trans f.lt.le,hb⟩]
  rw [← trial_eq f hz] at high
  rw [show Trade.val X l r = Trade.trial X l r z from rfl,Trade.add_trial f.lt.le g.lt.le]
  linarith

theorem split (w : Window X A B J) (hJ : 1 ≤ J) (hl : A ≤ l) (hr : r ≤ B)
    (e : Bin X l r) (big : 1000000*J ≤ n*(r-l)^3) :
    ∃ u, obs X u ∧ Bin X l u ∧ Bin X u r ∧ gain X l r + J < gain X l u + gain X u r := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have hd := sub_pos.mpr e.lt
  have hw := room hd (by linarith [w.left,w.right]) big
  obtain ⟨i,h₁,h₂⟩ := (filled w hJ (l:=l+(r-l)/3) (r:=r-(r-l)/3)
    (by linarith) (by linarith) (by linarith)).occ
  have f := filled w hJ hl (r:=X i) (by linarith)
    (by linarith [mul_lt_mul_of_pos_left h₁ hn])
  have g := filled w hJ (l:=X i) (by linarith) hr
    (by linarith [mul_le_mul_of_nonneg_left h₂ hn.le])
  exact ⟨X i,⟨i,rfl⟩,f,g,profit w hJ hl hr e big f g (by linarith) (by linarith)⟩



def Priced (X : Sample n) (K : ℕ) (p l r : ℝ) (m : ℕ) (s : ℝ) :=
  ∀ k t, Seg X (cap X K) (gain X) l r k t → t-p*k ≤ s-p*m

variable {m : ℕ} {s : ℝ} {bins : List (ℝ × ℝ)}

omit [NeZero n] in
theorem priced_menu {b : ℕ} {F G : Fin b → ℝ} {i : Fin b}
    (hs : (menu X K F G).best p i = ((m:ℝ),s)) : Priced X K p (F i) (G i) m s := by
  intro k t q
  have h : ((k:ℝ),t) ∈ choices X K (gain X) (F i) (G i) := mem_choices.mpr ⟨k,rfl,q⟩
  have hn : (choices X K (gain X) (F i) (G i)).Nonempty := ⟨_,h⟩
  have hu := ((menu X K F G).wins p i).2 ((k:ℝ),t)
    (by simpa only [menu,ite_eq_left hn] using h)
  rw [hs] at hu
  exact hu

theorem one_extra (w : Window X A B J) (hJ : 1 ≤ J) (hp : p ≤ J)
    (hl : A ≤ l) (hr : r ≤ B)
    (path : Chain X K l r m s bins) (opt : ∀ t, Seg X (cap X K) (gain X) l r (m+1) t → t ≤ s + p) :
    ∀ z ∈ bins, (n:ℝ)*(z.2-z.1)^3 < 1000000*J := by
  have single {a b : ℝ} (ha : A ≤ a) (hb : b ≤ B) (e : Bin X a b) (c : cap X K a b)
      (h : ∀ t, Seg X (cap X K) (gain X) a b 2 t → t ≤ gain X a b + p) :
      (n:ℝ)*(b-a)^3 < 1000000*J := by
    by_contra! hbig
    obtain ⟨u,cut,f,g,hi⟩ := split w hJ ha hb e hbig
    unfold cap at c
    rw [count_add X f.lt.le g.lt.le] at c
    have hu := h _ (.cons f (by unfold cap; omega) cut (.single g (by unfold cap; omega)))
    linarith
  induction path with
  | single e c =>
    intro z hz
    obtain rfl := List.mem_singleton.mp hz
    refine single hl hr e c (fun t q => ?_)
    exact opt _ q
  | @cons a b r k v tail e c cut q ih =>
    intro z hz
    rcases List.mem_cons.mp hz with he|ht
    · subst z
      refine single hl (q.lt.le.trans hr) e c (fun t f => ?_)
      have z := f.append cut q.seg
      rw [Nat.add_comm 2] at z
      have := opt _ z
      linarith
    apply ih (hl.trans e.lt.le) hr _ z ht
    intro t f
    have := opt _ (.cons e c cut f)
    linarith




theorem short (w : Window X A B J) (hJ : 1 ≤ J) (hp : p ≤ J)
    (hl : A ≤ l) (hr : r ≤ B)
    (path : Chain X K l r m s bins) (opt : Priced X K p l r m s) :
    ∀ z ∈ bins, (n:ℝ)*(z.2-z.1)^3 < 1000000*J := by
  apply one_extra w hJ hp hl hr path
  intro t q
  have h := opt _ _ q
  push_cast at h
  linarith

variable {pre post : List (ℝ × ℝ)}

theorem triple_cap (w : Window X A B J) (hJ : 1 ≤ J)
    (hprice : 8000000 * max J p ≤ n*d^3)
    (hd : 0 < d) (hsmall : J ≤ n*d/16) (hc : 8*n*d ≤ K)
    (path : Chain X K A B m s (pre ++ (l,x)::(x,y)::(y,r)::post))
    (opt : Priced X K p A B m s) : cap X K l r := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have hw : Window X A B (max J p) :=
    ⟨w.left,w.right,w.wide,w.level.trans (le_max_left _ _),
      fun a b ha hb hab => (w.scan a b ha hb hab).trans (le_max_left _ _)⟩
  have hs := short hw (hJ.trans (le_max_left _ _)) (le_max_right _ _) le_rfl le_rfl path opt
  have small (z) (hz : z ∈ pre ++ (l,x)::(x,y)::(y,r)::post) : z.2-z.1 < d/2 := by
    by_contra! he
    have hu := pow_le_pow_left₀ (by positivity : 0 ≤ d/2) he 3
    linarith [hs z hz,mul_le_mul_of_nonneg_left hu hn.le]
  have ht : r-l ≤ 3*d/2 := by
    have f : x-l < d/2 := small (l,x) (by simp)
    have g : y-x < d/2 := small (x,y) (by simp)
    have h : r-y < d/2 := small (y,r) (by simp)
    linarith
  have best : Replace.Best X K A B m s :=
    fun t q => by linarith [opt m t q]
  obtain ⟨hl,hr,h⟩ := Replace.extract path best
  have hu := w.upper hl hr (by linarith [h.first.width,h.mid.lt,h.last.lt])
  unfold cap
  apply Nat.cast_le (α:=ℝ) |>.mp
  linarith [mul_le_mul_of_nonneg_left ht hn.le,mul_pos hn hd]

omit [NeZero n] in
theorem price_range {W : ℝ} (hw : 600 ≤ W) (hs : Sizes n)
    (hp : 8000000*p ≤ W^3 * Pair.center n) :
    8000000*max (scanLevel n) p ≤ n*(Pair.cell n W)^3 := by
  have hn : 1 < n := by exact_mod_cast hs.sample
  rw [Pair.cell_cube hn]
  rcases max_choice (scanLevel n) p with h|h <;> rw [h]
  · have he := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 600) hw 3
    unfold Pair.center
    linarith [mul_le_mul_of_nonneg_right he (show 0 ≤ log n by linarith [hs.logLarge]),
      hs.level.2,hs.logLarge]
  exact hp

end Bisect


theorem Flanks.winner {n E D C P : ℕ} [NeZero n] {X : Sample n}
    {i j : Fin n} {a : Fin (Pair.joins n+1)} {W p l r : ℝ}
    (h : Flanks n E P) (hD : 1 ≤ D) (hx : Regular X)
    (w : Window X (start a) (stop a) (scanLevel n))
    (g : Pair.Geometry n (Pair.joins n) (Pair.cell n W))
    (hw : 600 ≤ W) (hp : 8000000*p ≤ W^3 * Pair.center n)
    {m : ℕ} {s : ℝ} {pre post : List (ℝ × ℝ)}
    (path : Chain X (pathCap n W) (start a) (stop a) m s
      (pre ++ (l,X i)::(X i,X j)::(X j,r)::post))
    (win : (menu X (pathCap n W) start stop).best p a = ((m:ℝ),s))
    (tiny : Rate.mass n (X i) (X j) ≤ size n D)
    (high : price n C ≤ excess X (X i) (X j))
    (level : 1 + 4/size n P ≤ price n C)
    (longL : 2*n*longWidth n ≤ Rate.mass n l (X i))
    (longR : 2*n*longWidth n ≤ Rate.mass n (X j) r)
    (safe : X ∉ excluded n E D C P (i,j)) :
    ∃ b, (rule h.grid D P (price n C)).Initial X (lower E a b) (upper E a b) (i,j) := by
  have hc : 8*n*Pair.cell n W ≤ (pathCap n W:ℝ) := by
    unfold pathCap
    push_cast
    linarith [g.cap_bounds.1]
  exact h.fitted hD hx w path (Replace.best_menu win) tiny high level longL longR
    (Bisect.triple_cap w h.grid.base.level.1 (Bisect.price_range hw h.grid.base hp)
      g.pos g.dense.le hc path (Bisect.priced_menu win)) safe

end OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation.Width.Short
