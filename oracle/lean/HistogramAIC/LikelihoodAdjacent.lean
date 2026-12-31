module
public import HistogramAIC.LikelihoodSharpGrid
import Mathlib.Tactic

/-! Charging exceptional adjacent pairs to individual bins.
See oracle/notes/likelihood-count.md, "Concentration on the price mesh in Lean". -/
open Set Real Filter
open scoped Topology NNReal
noncomputable section
@[expose] public section
namespace OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation.Width.Short

open Rate PoissonGrid Broad

namespace Adjacent
open Growth MeasureTheory
open scoped Classical
variable {n K m : ℕ} {X : Sample n} {l r s x y z : ℝ} {a : List Slack.Edge}

def Sparse (X : Sample n) :=
  ∀ {l r m}, Pile X (Pair.level n) l r m → m ≤ Pair.allowance n n

def remaining (X : Sample n) (x : ℝ) :=
  Nat.findGreatest (Pile X (Pair.level n) x 1) (Pair.allowance n n)

theorem exists_pile (hx : x ≤ 1) : Pile X (Pair.level n) x 1 (remaining X x) :=
  Nat.findGreatest_spec (Nat.zero_le _) (.empty hx)

theorem mono (h : Sparse X) (hxy : x ≤ y) (hy : y ≤ 1) :
    remaining X y ≤ remaining X x := by
  have e := (exists_pile (X:=X) hy).extend hxy
  exact Nat.le_findGreatest (h e) e

def endpoint (X : Sample n) (x : ℝ) : ℝ := if obs X x then 0 else 1

def fee (X : Sample n) (x y : ℝ) : ℝ :=
  (remaining X x:ℝ) - remaining X y + endpoint X x + endpoint X y

theorem endpoint_bounds (X : Sample n) (x : ℝ) :
    0 ≤ endpoint X x ∧ endpoint X x ≤ 1 := by
  unfold endpoint
  split <;> simp

theorem nonneg (h : Sparse X) (hxy : x ≤ y) (hy : y ≤ 1) : 0 ≤ fee X x y := by
  have u : (remaining X y:ℝ) ≤ remaining X x := by exact_mod_cast mono h hxy hy
  unfold fee
  linarith [(endpoint_bounds X x).1,(endpoint_bounds X y).1]

theorem pair (h : Sparse X) (hz : z ≤ 1) (e : Bin X x y) (f : Bin X y z)
    (cut : obs X y) (cheap : fee X x y + fee X y z < 1) :
    excess X x y + excess X y z < 2*Pair.price n := by
  have u : (remaining X z:ℝ) ≤ remaining X x := by
    exact_mod_cast mono h (e.lt.trans f.lt).le hz
  have v := (endpoint_bounds X y).1
  unfold fee at cheap
  have observed (a : ℝ) (ha : endpoint X a < 1) : obs X a := by
    by_contra nh
    simp [endpoint,nh] at ha
  have ax := observed x (by linarith [(endpoint_bounds X z).1])
  have az := observed z (by linarith [(endpoint_bounds X x).1])
  by_contra! high
  unfold Pair.price at high
  have p := Pile.add le_rfl ax cut az e f (by linarith : (Pair.level n:ℝ)+1 ≤
    excess X x y + excess X y z) (exists_pile hz)
  have hu : remaining X z + 1 ≤ remaining X x := Nat.le_findGreatest (h p) p
  have hu' : (remaining X z:ℝ) + 1 ≤ remaining X x := by exact_mod_cast hu
  linarith [(endpoint_bounds X z).1,(endpoint_bounds X x).1]


theorem path (q : Chain X K l r m s a) :
    tally a (fee X) = (remaining X l:ℝ) - remaining X r + endpoint X l + endpoint X r := by
  induction q with
  | single => simp [tally,fee]
  | cons e c cut t ih =>
    rw [show ∀ b t F, tally (b::t) F = F b.1 b.2 + tally t F by simp [tally],ih,fee]
    simp only [endpoint,ite_eq_left cut]
    ring

theorem budget : ∀ᶠ n : ℕ in atTop, (Pair.allowance n n:ℝ) ≤ scale n/log n := by
  have h : Bound (fun n => 8*H n+1) 0 1 := by
    have u : Bound (fun n => log n) 0 1 := by simpa using logPower 1
    simpa [H] using ((((Growth.const 2).fit (r:=0) (s:=1) (by norm_num)).add u).scale 8).add
      ((Growth.const 1).fit (by norm_num))
  have hr : Bound root (1/3) 0 := by unfold root; simpa [mon] using monoBound (1/3) 0
  have hb := ((h.fit (r:=1/3) (s:=-2) (by norm_num)).add
    ((hr.div (invLogPower 2)).fit (by norm_num)))
  have u := ((hb.mul (logPower 1)).mul invScale).vanish (by norm_num)
  filter_upwards [Growth.pos,u.eventually (ge_mem_nhds zero_lt_one)] with n hn hu
  obtain ⟨hp,hl⟩ := hn
  have hn' : 0 < n := by exact_mod_cast hp
  have hs : 0 < scale n := by unfold scale root factor; positivity
  have he := Pair.allowance_le hn' n
  rw [Pair.root_exp hn'] at he
  have hm : root n / H n ^ 2 ≤ root n / log n ^ 2 := by
    have : 0 ≤ root n := by unfold root; positivity
    have : log n ≤ H n := by unfold H; linarith
    gcongr
  change (8*H n+1+root n/(log n)^2)*(log n)^1*(scale n)⁻¹ ≤ 1 at hu
  rw [pow_one,← div_eq_mul_inv,div_le_iff₀ hs] at hu
  rw [le_div_iff₀ hl]
  exact (mul_le_mul_of_nonneg_right (by linarith :
    (Pair.allowance n n:ℝ) ≤ 8*H n+1+root n/(log n)^2) hl.le).trans (by linarith)


theorem uniform : ∀ᶠ n : ℕ in atTop,
    ∃ F : Set (Sample n), MeasurableSet F ∧ (iid n).real F ≤ 1/(n:ℝ)^4 ∧
      ∀ X ∉ F, Sparse X ∧
        ∀ (j K : ℕ) (q : Fin (j+1) → ℕ) (s : Fin (j+1) → ℝ) (a : Fin (j+1) → List Slack.Edge),
          (∀ i, Chain X K (start i) (stop i) (q i) (s i) (a i)) →
          ∑ i, tally (a i) (fee X) ≤ scale n/log n + 2*((j:ℝ)+1) := by
  filter_upwards [budget,eventually_gt_atTop 0] with n hb hn
  have : NeZero n := ⟨hn.ne'⟩
  let S := {X : Sample n | ∃ l r, Pile X (Pair.level n) l r (Pair.allowance n n+1)}
  refine ⟨toMeasurable (iid n) S,measurableSet_toMeasurable _ _,?_,?_⟩
  · rw [Measure.real_def,measure_toMeasurable]
    apply (iid_observed (Pair.step_pos n) (Pair.step_le n) (Pair.mesh_size hn)
      (Pair.level n) (Pair.allowance n n+1)).trans
    refine le_trans ?_ (Pair.pair_tail hn n)
    exact le_mul_of_one_le_left (by unfold Rate.charge; positivity) (by simp)
  intro X hx
  constructor
  · intro l r m p
    by_contra! ht
    exact hx (subset_toMeasurable _ S ⟨l,r,p.trim ht⟩)
  intro j K q s a paths
  have g := (equal_blocks j).1
  have u (i : Fin (j+1)) : tally (a i) (fee X) ≤
      ((remaining X (start i):ℝ) - remaining X (stop i)) + 2 := by
    rw [path (paths i)]
    linarith [(endpoint_bounds X (start i)).2,(endpoint_bounds X (stop i)).2]
  apply le_trans (Finset.sum_le_sum (fun i _ => u i))
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← neg_sub,← Finset.sum_sub_distrib]
  have he := Variation.telescope g.adj (fun x => (remaining X x:ℝ))
  rw [he,g.first,g.last,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have h0 : remaining X 0 ≤ Pair.allowance n n := Nat.findGreatest_le _
  push_cast
  linarith [show (remaining X 0:ℝ) ≤ Pair.allowance n n by exact_mod_cast h0,
    Nat.cast_nonneg (α:=ℝ) (remaining X 1)]


open Slack
variable [nz : NeZero n] {W p δ A B : ℝ}

include nz in
theorem narrow (hl : 0 ≤ x) (e : Bin X x y)
    (hs : Rate.mass n x y ≤ 2*n*longWidth n) : y-x ≤ 4*longWidth n := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero nz.out
  have ha : OracleCount.cdf y-OracleCount.cdf x ≥ (y-x)/2 := by
    unfold OracleCount.cdf
    nlinarith [e.lt]
  unfold Rate.mass at hs
  apply le_of_mul_le_mul_left _ hn
  linarith [mul_le_mul_of_nonneg_left ha hn.le]

def begins (n : ℕ) (b c d : Edge) : ℝ :=
  if 2*n*longWidth n ≤ Rate.mass n b.1 b.2 ∧ Rate.mass n c.1 c.2 < 2*n*longWidth n ∧
    Rate.mass n d.1 d.2 < 2*n*longWidth n then 1 else 0

def bill (X : Sample n) (x y : ℝ) := LongGrid.bad X x y + fee X x y

theorem starts (h : Sparse X) (small : Strip.Small n W 8)
    (w : Window X 0 1 (scanLevel n))
    (margin : 2304*LongGrid.level n + 2*Pair.price n + 1 + δ ≤ 2*p)
    (hl : 0 ≤ A) (hr : B ≤ 1) (q : Chain X (pathCap n W) A B m s a)
    (loss : Edge → Edge → Edge → ℝ) (pos : ∀ b c d, 0 ≤ loss b c d)
    (best : ∀ pre l x y r post, a = pre ++ (l,x)::(x,y)::(y,r)::post →
      loss (l,x) (x,y) (y,r) < 1 → cap X (pathCap n W) l r ∧
        ¬ improvesBy X (pathCap n W) p δ (l,x) (x,y) (y,r)) :
    windows (begins n) a ≤ windows loss a + 3*tally a (bill X) := by
  rw [add_comm,← sub_le_iff_le_add,← Isolated.sub_windows]
  apply triple_le
  · rintro ⟨u,v⟩ hv
    obtain ⟨_,e,hv⟩ := Retain.inside q hv
    exact add_nonneg (Isolated.bad_nonneg _ _ _) (nonneg h e.lt.le (hv.trans hr))
  rintro pre ⟨l,x⟩ ⟨x',y⟩ ⟨y',r⟩ post eq
  subst a
  have ex : x = x' := adjacent (pre:=pre) q
  have ey : y = y' := adjacent (pre:=pre ++ [(l,x)]) (b:=(x',y)) (c:=(y',r))
    (post:=post) (by simpa only [List.append_assoc,List.singleton_append] using q :
      Chain X (pathCap n W) A B m s ((pre ++ [(l,x)]) ++ (x',y)::(y',r)::post))
  subst x' y'
  obtain ⟨u,f,v⟩ := Retain.inside q (l:=l) (r:=x) (by simp)
  obtain ⟨_,e,t⟩ := Retain.inside q (l:=x) (r:=y) (by simp)
  obtain ⟨_,g,b⟩ := Retain.inside q (l:=y) (r:=r) (by simp)
  have h₁ := nonneg h f.lt.le (v.trans hr)
  have h₂ := nonneg h e.lt.le (t.trans hr)
  have h₃ := nonneg h g.lt.le (b.trans hr)
  have a₁ := Isolated.bad_nonneg X l x
  have a₂ := Isolated.bad_nonneg X x y
  have a₃ := Isolated.bad_nonneg X y r
  have hp := pos (l,x) (x,y) (y,r)
  simp only [begins,bill]
  split
  case isFalse => linarith
  rename_i test
  obtain ⟨left,mid,last⟩ := test
  by_contra! fail
  obtain ⟨hc,no⟩ := best pre l x y r post rfl (by linarith)
  have hleft : excess X l x ≤ 2304*LongGrid.level n := by
    by_contra! ht
    have : LongGrid.bad X l x = 1 := ite_eq_left ⟨left,ht⟩
    linarith
  have cut : obs X y := by
    by_contra nh
    have hv : (remaining X y:ℝ) ≤ remaining X x := by
      exact_mod_cast mono h e.lt.le (t.trans hr)
    have he : endpoint X y = 1 := by simp [endpoint,nh]
    unfold fee at fail h₁ h₂ h₃
    linarith [(endpoint_bounds X x).1]
  have hh := pair h (b.trans hr) e g cut (by linarith)
  apply no
  apply small.absorb w (hl.trans u) (b.trans hr) hc f e g
  · have hx := (hl.trans u).trans f.lt.le
    linarith [narrow hx e mid.le,narrow (hx.trans e.lt.le) g last.le]
  linarith

end Adjacent
end OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation.Width.Short
