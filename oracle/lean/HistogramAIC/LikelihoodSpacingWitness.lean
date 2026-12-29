module
public import HistogramAIC.LikelihoodStripCost
import Mathlib.Tactic

/-! Simultaneous spacing witnesses on subintervals of the short scale.
See oracle/notes/likelihood-count.md, "Concentration on the price mesh in Lean". -/
open Set Real Filter
open scoped Topology NNReal
noncomputable section
@[expose] public section
namespace OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation.Width.Short

open Rate PoissonGrid Broad

namespace Witness

open MeasureTheory

variable {n m : ℕ} {X : Sample n} {l r x y t : ℝ}

theorem singleton (hl : 0 ≤ l) (hr : r ≤ 1) (e : Bin X l r) (hc : binCount X l r = 1) :
    gain X l r - excess X l r ≤ 2 := by
  have he : (2:ℝ) = (binCount X l r:ℝ)*2 := by simp [hc]
  rw [Rate.residual_eq e hl hr]
  conv_rhs => rw [he]
  unfold binCount
  push_cast
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  split
  · rename_i hi
    have hp : 0 < density (X i) := by unfold density; linarith [hi.1]
    have hd : 0 < density ((l+r)/2) := by unfold density; linarith [e.lt]
    have ha := log_le_sub_one_of_pos (div_pos hd hp)
    rw [log_div hd.ne' hp.ne'] at ha
    have hu : density ((l+r)/2) / density (X i) ≤ 3 := by
      rw [div_le_iff₀ hp]
      unfold density
      linarith [hi.1,e.lt]
    linarith
  simp

theorem find (hw : Windows X m t) (reg : Regular X) (ht : 2 ≤ t)
    (hl : 0 ≤ l) (hr : r ≤ 1) (h : l ≤ r) (hc : m+2 ≤ binCount X l r) :
    ∃ a b, l < a ∧ b < r ∧ obs X a ∧ obs X b ∧ Bin X a b ∧ binCount X a b = 1 ∧
      t - log t - 5 ≤ excess X a b := by
  have he : rank X r = rank X l + binCount X l r := count_add X hl h
  have hn := rank_le X r
  let i : Fin n := ⟨rank X l,by omega⟩
  let j : Fin n := ⟨rank X l + m,by omega⟩
  obtain ⟨a,b,oa,ob,ha,hb,e,c,g⟩ := hw.trial reg ht i j le_rfl
  change rank X l + 1 ≤ rank X a at ha
  change rank X b ≤ rank X l + m + 1 at hb
  have hu : l < a := (rank_mono X).reflect_lt (by omega)
  have hv : b < r := (rank_mono X).reflect_lt (by omega)
  exact ⟨a,b,hu,hv,oa,ob,e,c,by linarith [singleton (hl.trans hu.le) (hv.le.trans hr) e c]⟩

def ranks (n : ℕ) := ⌊n*longWidth n/64⌋₊

structure Size (n : ℕ) : Prop where
  base : Sizes n
  large : 1024*scanLevel n ≤ n*longWidth n
  factor_ge : 1 ≤ factor n
  level : 2 ≤ price n 12
  loglog : 5 ≤ log (log n)

theorem scheduled : ∀ᶠ n : ℕ in atTop, Size n := by
  have he := (((Growth.level.scale 1024).mul Growth.width_inv).div
    Growth.invSample).vanish (by norm_num)
  have ht : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [sizes,he.eventually (gt_mem_nhds zero_lt_one),Mean.scales.2.1.eventually_ge_atTop 1,
    price_level 12 0,(tendsto_log_atTop.comp ht).eventually_ge_atTop 5] with n h hs hf hp hl
  refine ⟨h,?_,hf,?_,hl⟩
  · have hn := h.pos
    have hlog : 0 < log n := by linarith [h.logLarge]
    have hw : 0 < longWidth n := by unfold longWidth Pair.cell scale root factor; positivity
    change 1024*scanLevel n*(longWidth n)⁻¹/n < 1 at hs
    rw [← div_eq_mul_inv,div_lt_iff₀ hn,div_lt_iff₀ hw] at hs
    linarith
  · norm_num [size] at hp
    linarith


namespace Size

variable (s : Size n)
include s

theorem depth : 8*log n ≤ (ranks n:ℝ)*exp (-price n 12) := by
  have hn := s.base.pos
  have hl := s.base.logLarge
  have hp : 0 < log n := by linarith
  have hsc : 0 < scale n := by unfold scale root factor; positivity
  have hm : n*longWidth n ≤ 128*(ranks n:ℝ) := by
    have hf : n*longWidth n/64 < (ranks n:ℝ)+1 := Nat.lt_floor_add_one _
    linarith [s.large,s.base.level.1]
  have ha : (n:ℝ) ≤ 256*ranks n*scale n*(log n)^8 := by
    unfold longWidth Pair.cell at hm
    field_simp at hm
    linarith
  have he := mul_le_mul_of_nonneg_right ha (exp_pos (-Pair.center n)).le
  rw [Pair.root_exp (show 0 < n by exact_mod_cast hn)] at he
  have hb : 1 ≤ 256*ranks n*exp (-Pair.center n)*(log n)^8 := by
    apply le_of_mul_le_mul_left _ hsc
    have hu : scale n ≤ root n := div_le_self (by unfold root; positivity) s.factor_ge
    linarith
  have eq : exp (-price n 12) = exp (-Pair.center n)*(log n)^12 := by
    unfold price
    rw [neg_sub,sub_eq_neg_add,exp_add,exp_natCast_mul,exp_log hp]
  rw [eq]
  have hg := mul_le_mul_of_nonneg_right hb (show 0 ≤ (log n)^4 by positivity)
  have hd := pow_le_pow_right₀ (by linarith : 1 ≤ log n) (by decide : 2 ≤ 4)
  nlinarith [mul_le_mul_of_nonneg_right hl hp.le]

theorem failure : (iid n).real {X | ¬ Windows X (ranks n) (price n 12)} ≤ 1/(n:ℝ)^4 := by
  have hn := s.base.sample
  have hn0 := s.base.pos
  let : NeZero n := ⟨by exact_mod_cast hn0.ne'⟩
  have hn' : 3 ≤ (n:ℝ) := by linarith [s.base.logLarge,log_le_sub_one_of_pos hn0]
  have hb : exp (-(ranks n:ℝ)*exp (-price n 12)) ≤ 1/(n:ℝ)^8 := by
    rw [one_div,← exp_log (show 0 < (n:ℝ)^8 by positivity),← exp_neg,exp_le_exp,log_pow]
    push_cast
    linarith [s.depth]
  have hc : exp 1 * √(n:ℝ) ≤ (n:ℝ)^2 := by
    rw [sq]
    exact mul_le_mul (by linarith [exp_one_lt_d9]) (by nlinarith [sq_sqrt hn0.le])
      (by positivity) hn0.le
  refine (windows_bound (ranks n) (by linarith [s.level] : 0 ≤ price n 12)).trans ?_
  calc
    _ ≤ (n:ℝ)^2 * ((n:ℝ)^2 * (1/(n:ℝ)^8)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hc hb (by positivity) (by positivity)) (by positivity)
    _ = _ := by field_simp

theorem reward : price n 14 ≤ price n 12 - log (price n 12) - 5 := by
  have ha : price n 12 ≤ log n := by
    unfold price Pair.center
    push_cast
    linarith [s.loglog,s.base.logLarge]
  have he := log_le_log (by linarith [s.level] : 0 < price n 12) ha
  unfold price at *
  push_cast at *
  linarith [s.loglog]

end Size

def Available (X : Sample n) :=
  ∀ l r : ℝ, 0 ≤ l → r ≤ 1 → longWidth n/4 ≤ r-l →
    ∃ a b, l < a ∧ b < r ∧ obs X a ∧ obs X b ∧ Bin X a b ∧ binCount X a b = 1 ∧
      price n 14 ≤ excess X a b

theorem available [NeZero n] (s : Size n) (hw : Windows X (ranks n) (price n 12))
    (reg : Regular X) (w : Window X 0 1 (scanLevel n)) : Available X := by
  intro l r hl hr hd
  have hn := s.base.pos
  have hj := s.base.level.1
  have hu := mul_le_mul_of_nonneg_left hd hn.le
  have hz : 1/(n:ℝ) ≤ r-l := (div_le_iff₀ hn).mpr (by linarith [s.large])
  have hp : l < r := by linarith [show 0 < 1/(n:ℝ) by positivity]
  have he := (abs_le.mp (w.basic hl hr hz)).1
  have ha : (r-l)/2 ≤ cdf r-cdf l := by unfold cdf; nlinarith
  unfold Rate.mass at he
  have hm : (ranks n:ℝ) ≤ n*longWidth n/64 :=
    Nat.floor_le (by linarith [s.large] : 0 ≤ (n:ℝ)*longWidth n/64)
  have hc : ranks n + 2 ≤ binCount X l r := by
    apply Nat.cast_le (α:=ℝ) |>.mp
    push_cast
    linarith [s.large,mul_le_mul_of_nonneg_left ha hn.le,
      sq_nonneg (√(scanLevel n)-√(binCount X l r:ℝ)),sq_sqrt w.level,
      sq_sqrt (Nat.cast_nonneg (α:=ℝ) (binCount X l r))]
  obtain ⟨a,b,h₁,h₂,h₃,h₄,e,c,g⟩ := find hw reg s.level hl hr hp.le hc
  exact ⟨a,b,h₁,h₂,h₃,h₄,e,c,s.reward.trans g⟩

theorem event : ∀ᶠ n : ℕ in atTop,
    ∃ F : Set (Sample n), MeasurableSet F ∧ (iid n).real F ≤ 1/(n:ℝ)^4 ∧
      ∀ X ∉ F, Regular X → Window X 0 1 (scanLevel n) → Available X := by
  filter_upwards [scheduled] with n s
  let : NeZero n := ⟨by exact_mod_cast s.base.pos.ne'⟩
  let S := {X : Sample n | ¬ Windows X (ranks n) (price n 12)}
  refine ⟨toMeasurable (iid n) S,measurableSet_toMeasurable _ _,?_,?_⟩
  · rw [Measure.real_def,measure_toMeasurable]
    exact s.failure
  intro X hX
  apply available s
  exact by_contra fun he => hX (subset_toMeasurable _ S he)

theorem candidate [NeZero n] (s : Size n)
    (w : Window X 0 1 (scanLevel n)) (av : Available X)
    (hl : 0 ≤ l) (hr : r ≤ 1)
    (f : Bin X l x) (e : Bin X x y) (g : Bin X y r)
    (short : Rate.mass n x y ≤ 2*n*longWidth n)
    (long : 2*n*longWidth n ≤ Rate.mass n y r)
    : ∃ a b, Bin X l a ∧ Bin X a b ∧ Bin X b r ∧ obs X a ∧ obs X b ∧
        max y b - min x a ≤ 4*longWidth n ∧ price n 14 ≤ excess X a b := by
  have hn := s.base.pos
  have hj := s.base.level.1
  have hu : 0 < longWidth n := pos_of_mul_pos_right (by linarith [s.large] :
    0 < (n:ℝ)*longWidth n) hn.le
  have ht : y-x ≤ 4*longWidth n := by
    have ha : (y-x)/2 ≤ cdf y-cdf x := by unfold cdf; nlinarith [e.lt,f.lt]
    unfold Rate.mass at short
    apply le_of_mul_le_mul_left _ hn
    linarith [mul_le_mul_of_nonneg_left ha hn.le]
  have hd : longWidth n ≤ r-y := by
    have ha : cdf r-cdf y ≤ 2*(r-y) := by unfold cdf; nlinarith [g.lt]
    unfold Rate.mass at long
    apply le_of_mul_le_mul_left _ hn
    linarith [mul_le_mul_of_nonneg_left ha hn.le]
  obtain ⟨a,b,ha,hb,oa,ob,z,_,hz⟩ := av x (x+longWidth n/4)
    (hl.trans f.lt.le) (by linarith [e.lt]) (by linarith)
  have left : Bin X l a := by
    obtain ⟨i,hi⟩ := f.occ
    exact ⟨by linarith [f.width],i,hi.1,hi.2.trans ha.le⟩
  have right := Bisect.filled w hj (l:=b) (by linarith [z.lt,f.lt]) hr
    (by linarith [s.large,mul_lt_mul_of_pos_left hb hn,mul_le_mul_of_nonneg_left hd hn.le,
      mul_lt_mul_of_pos_left e.lt hn])
  refine ⟨a,b,left,z,right,oa,ob,?_,hz⟩
  rw [min_eq_left ha.le,sub_le_iff_le_add]
  exact max_le (by linarith) (by linarith)

theorem move [NeZero n] {W p δ : ℝ} (s : Size n) (h : Strip.Small n W 4)
    (w : Window X 0 1 (scanLevel n)) (av : Available X)
    (hl : 0 ≤ l) (hr : r ≤ 1) (c : cap X (pathCap n W) l r)
    (f : Bin X l x) (e : Bin X x y) (g : Bin X y r)
    (short : Rate.mass n x y ≤ 2*n*longWidth n)
    (long : 2*n*longWidth n ≤ Rate.mass n y r)
    (low : excess X x y + excess X l x + excess X y r + 1 + δ ≤ price n 14) :
    Slack.improvesBy X (pathCap n W) p δ (l,x) (x,y) (y,r) := by
  obtain ⟨a,b,left,z,right,oa,ob,hu,hz⟩ := candidate s w av hl hr f e g short long
  exact h.move w hl hr c f e g left z right oa ob hu (low.trans hz)

open Slack

open scoped Classical in
def deficit (X : Sample n) (W : ℝ) (a b c : Edge) : ℝ :=
  if cap X (pathCap n W) a.1 c.2 ∧ Rate.mass n b.1 b.2 ≤ 2*n*longWidth n ∧
      2*n*longWidth n ≤ Rate.mass n c.1 c.2 then
    max 0 (price n 14 - excess X b.1 b.2 - excess X a.1 a.2 - excess X c.1 c.2 - 1)
  else 0

variable [NeZero n] {W p A B u : ℝ} {a : List Edge}

theorem certificate (s : Size n) (h : Strip.Small n W 4)
    (w : Window X 0 1 (scanLevel n)) (av : Available X)
    (hl : 0 ≤ A) (hr : B ≤ 1) (q : Chain X (pathCap n W) A B m u a) :
    Improves X (pathCap n W) p a (deficit X W) := by
  intro pre l x y r post eq hp
  subst a
  have hf := Retain.inside q (l:=l) (r:=x) (by simp)
  have he := Retain.inside q (l:=x) (r:=y) (by simp)
  have hg := Retain.inside q (l:=y) (r:=r) (by simp)
  change improvesBy X (pathCap n W) p (deficit X W (l,x) (x,y) (y,r)) (l,x) (x,y) (y,r)
  simp only [deficit] at hp ⊢
  split at hp
  · rename_i hu
    rw [ite_eq_left hu,max_eq_right ((lt_max_iff.mp hp).resolve_left (lt_irrefl _)).le]
    apply move s h w av (hl.trans hf.1) (hg.2.2.trans hr) hu.1 hf.2.1 he.2.1 hg.2.1
      hu.2.1 hu.2.2
    linarith
  · exact (lt_irrefl _ hp).elim

theorem total {b : ℕ} {L R : Fin b → ℝ} {q : Fin b → ℕ}
    {bins : Fin b → List Edge} {ε : ℝ}
    (s : Size n) (h : Strip.Small n W 4) (w : Window X 0 1 (scanLevel n)) (av : Available X)
    (hl : ∀ i, 0 ≤ L i) (hr : ∀ i, R i ≤ 1)
    (paths : ∀ i, Chain X (pathCap n W) (L i) (R i) (q i) (tally (bins i) (gain X)) (bins i))
    (near : (menu X (pathCap n W) L R).W p ≤
      (∑ i, tally (bins i) (gain X))-p*(↑(∑ i, q i : ℕ))+ε) :
    ∑ i, windows (deficit X W) (bins i) ≤ 3*ε :=
  overlap (f:=fun _ => deficit X W) paths near
    (fun i => certificate s h w av (hl i) (hr i) (paths i))

theorem winner (s : Size n) (h : Strip.Small n W 4)
    (w : Window X 0 1 (scanLevel n)) (av : Available X)
    (hl : 0 ≤ A) (hr : B ≤ 1) (q : Chain X (pathCap n W) A B m u a)
    (opt : Bisect.Priced X (pathCap n W) p A B m u) :
    windows (deficit X W) a ≤ 0 :=
  Slack.winner q opt (certificate s h w av hl hr q)

end Witness
end OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation.Width.Short
