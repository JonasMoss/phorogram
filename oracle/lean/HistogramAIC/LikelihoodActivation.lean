module
public import HistogramAIC.LikelihoodRunCount
import Mathlib.Tactic

/-! Counting short bins without a certified cell motion.
See oracle/notes/likelihood-count.md, "Concentration on the price mesh in Lean". -/
open Set Real Filter
open scoped Topology NNReal
noncomputable section
@[expose] public section
namespace OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation.Width.Short

open Rate PoissonGrid Broad

namespace Activation
open Slack
open scoped Classical
variable {n C D E P K m k : ℕ} {X : Sample n} {l r x y A B s W p : ℝ}
  {a : Fin (Pair.joins n+1)} {bins : List Edge}

def hits (X : Sample n) (E D C P : ℕ) (r : ℝ) :=
  ∑ z : Fin n × Fin n, if X z.2 ≤ r then
    (excluded n E D C P z).indicator (fun _ => (1:ℝ)) X else 0

theorem increment (h : l ≤ r) (z : Fin n × Fin n) :
    0 ≤ (if X z.2 ≤ r then (excluded n E D C P z).indicator (fun _ => (1:ℝ)) X else 0) -
      (if X z.2 ≤ l then (excluded n E D C P z).indicator (fun _ => (1:ℝ)) X else 0) := by
  have hn : 0 ≤ (excluded n E D C P z).indicator (fun _ => (1:ℝ)) X :=
    indicator_nonneg (fun _ _ => zero_le_one) _
  split_ifs <;> linarith

theorem mono (h : l ≤ r) : hits X E D C P l ≤ hits X E D C P r := by
  unfold hits
  rw [← sub_nonneg,← Finset.sum_sub_distrib]
  exact Finset.sum_nonneg (fun z _ => increment h z)

theorem single {i j : Fin n} (h : X i < X j) (bad : X ∈ excluded n E D C P (i,j)) :
    1 ≤ hits X E D C P (X j) - hits X E D C P (X i) := by
  unfold hits
  rw [← Finset.sum_sub_distrib]
  apply le_trans _ (Finset.single_le_sum (fun z _ => increment h.le z)
    (Finset.mem_univ (i,j)))
  simp [h.not_ge,bad]

theorem last (X : Sample n) (E D C P : ℕ) :
    hits X E D C P 1 - hits X E D C P 0 ≤ Insert.total (excluded n E D C P) X := by
  unfold hits Insert.total
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro z _
  have hn : 0 ≤ (excluded n E D C P z).indicator (fun _ => (1:ℝ)) X :=
    indicator_nonneg (fun _ _ => zero_le_one) _
  split_ifs <;> linarith

def bill (X : Sample n) (E D C P : ℕ) (l r : ℝ) :=
  Sharp.bad X C D l r + (hits X E D C P r - hits X E D C P l)

theorem nonneg (h : l ≤ r) : 0 ≤ bill X E D C P l r := by
  apply add_nonneg _ (sub_nonneg.mpr (mono h))
  unfold Sharp.bad
  split <;> norm_num

theorem path (z : Chain X K l r m s bins) :
    tally bins (bill X E D C P) = tally bins (Sharp.bad X C D) +
      (hits X E D C P r - hits X E D C P l) := by
  induction z with
  | single => simp [tally,bill]
  | cons e _ _ _ ih =>
    simp only [tally,List.map_cons,List.sum_cons] at ih ⊢
    rw [bill]
    linarith

variable [NeZero n]

def active (g : Scale n E) (D C P : ℕ) (X : Sample n) (a : Fin (Pair.joins n+1)) (x y : ℝ) :=
  Rate.mass n x y ≤ size n D ∧ price n C ≤ excess X x y ∧
    ∃ i j b, X i = x ∧ X j = y ∧
      (rule g D P (price n C)).Initial X (lower E a b) (upper E a b) (i,j)

def miss (g : Scale n E) (D C P : ℕ) (X : Sample n) (a : Fin (Pair.joins n+1)) (x y : ℝ) : ℝ :=
  if Run.short n (x,y) ∧ ¬active g D C P X a x y then 1 else 0


omit [NeZero n] in
theorem bound (g : Scale n E) (z : Chain X K (start a) (stop a) m s bins)
    (loss : Edge → Edge → Edge → ℝ) (pos : ∀ b c d, 0 ≤ loss b c d)
    (cert : ∀ pre l (i j : Fin n) r post,
      bins = pre ++ (l,X i)::(X i,X j)::(X j,r)::post →
      loss (l,X i) (X i,X j) (X j,r) < 1 →
      Rate.mass n (X i) (X j) ≤ size n D → price n C ≤ excess X (X i) (X j) →
      2*n*longWidth n ≤ Rate.mass n l (X i) → 2*n*longWidth n ≤ Rate.mass n (X j) r →
      X ∉ excluded n E D C P (i,j) →
      ∃ b, (rule g D P (price n C)).Initial X (lower E a b) (upper E a b) (i,j)) :
    tally bins (miss g D C P X a) ≤ windows (Isolated.low X C) bins + windows loss bins +
      3*tally bins (bill X E D C P) + 2*Run.links n bins + 2 := by
  let f := fun b c d : Edge =>
    if Isolated.isolated n b c d then miss g D C P X a c.1 c.2 else 0
  have h : tally bins (miss g D C P X a) ≤ windows f bins + 2*Run.links n bins + 2 := by
    apply Run.reduce
    · intros; unfold miss; split <;> norm_num
    · rintro ⟨x,y⟩ _ h
      simp [miss,h]
    · intros; unfold f miss; split_ifs <;> norm_num
    intro b c d _ iso
    simp [f,iso]
  apply h.trans
  suffices windows f bins - windows (Isolated.low X C) bins - windows loss bins ≤
      3*tally bins (bill X E D C P) by linarith
  rw [← Isolated.sub_windows,← Isolated.sub_windows]
  have hb : ∀ b ∈ bins, 0 ≤ bill X E D C P b.1 b.2 := by
    rintro ⟨u,v⟩ hu
    exact nonneg (Retain.inside z hu).2.1.lt.le
  apply triple_le hb
  rintro pre ⟨l,x⟩ ⟨x',y⟩ ⟨y',r⟩ post eq
  subst bins
  have ex : x = x' := adjacent (pre:=pre) z
  have ey : y = y' := adjacent (pre:=pre ++ [(l,x)]) (b:=(x',y)) (c:=(y',r))
    (post:=post) (by simpa only [List.append_assoc,List.singleton_append] using z :
      Chain X K (start a) (stop a) m s ((pre ++ [(l,x)]) ++ (x',y)::(y',r)::post))
  subst x' y'
  have h₁ : 0 ≤ bill X E D C P l x := hb (l,x) (by simp)
  have h₂ : 0 ≤ bill X E D C P x y := hb (x,y) (by simp)
  have h₃ : 0 ≤ bill X E D C P y r := hb (y,r) (by simp)
  have hp := pos (l,x) (x,y) (y,r)
  have hlow : 0 ≤ Isolated.low X C (l,x) (x,y) (y,r) := by
    unfold Isolated.low; split <;> norm_num
  simp only [f,miss]
  split
  case isFalse => linarith
  rename_i iso
  split
  case isFalse => linarith
  rename_i test
  by_contra! fail
  have high : price n C ≤ excess X x y := by
    by_contra! low
    have : Isolated.low X C (l,x) (x,y) (y,r) = 1 := ite_eq_left ⟨iso,low⟩
    linarith
  have cheap : bill X E D C P x y < 1 := by linarith
  have mid := (Retain.inside z (l:=x) (r:=y) (by simp)).2.1
  unfold bill at cheap
  have tiny : Rate.mass n x y ≤ size n D := by
    by_contra! large
    rw [Sharp.bad,ite_eq_left ⟨large.le,high⟩] at cheap
    linarith [mono (X:=X) (E:=E) (D:=D) (C:=C) (P:=P) mid.lt.le]
  have hloss : loss (l,x) (x,y) (y,r) < 1 := by linarith
  have cuts : obs X x ∧ obs X y := by
    obtain ⟨_,_,t⟩ := Run.three (pre:=pre) z
    generalize Replace.three X l r x y = v at t
    cases t with
    | cons _ _ hx tail =>
      cases tail with
      | cons _ _ hy _ => exact ⟨hx,hy⟩
  obtain ⟨⟨i,rfl⟩,⟨j,rfl⟩⟩ := cuts
  have safe : X ∉ excluded n E D C P (i,j) := by
    intro bad
    have hu := single mid.lt bad
    unfold Sharp.bad at cheap
    split at cheap <;> linarith
  obtain ⟨b,init⟩ := cert pre l i j r post rfl hloss tiny high iso.1 iso.2.2 safe
  exact test.2 ⟨tiny,high,i,j,b,rfl,rfl,init⟩


structure Ready (X : Sample n) (E D C P : ℕ) (W : ℝ) : Prop where
  base : Isolated.Control X W
  flank : Flanks n E P
  regular : Regular X
  large : 221200 ≤ C
  depth : 1 ≤ D
  level : 1 + 4/size n P ≤ price n C

omit [NeZero n] in
theorem Ready.window (h : Ready X E D C P W)
    (z : Chain X K (start a) (stop a) m s bins) :
    Window X (start a) (stop a) (scanLevel n) := by
  have g := (equal_blocks (Pair.joins n)).1
  refine ⟨g.lo a,g.hi a,?_,h.base.scan.level,
    fun u v hu hv => h.base.scan.scan u v ((g.lo a).trans hu) (hv.trans (g.hi a))⟩
  cases z with
  | single e _ => exact e.width
  | cons e _ _ tail => linarith [e.width,tail.lt]

theorem Ready.fitted (h : Ready X E D C P W)
    (z : Chain X (pathCap n W) (start a) (stop a) m s bins) (hv : Valid (mle n k X) X) :
    tally bins (miss h.flank.grid D C P X a) ≤ 2*Retain.damage k X bins +
      3*tally bins (LongGrid.bad X) + 3*tally bins (bill X E D C P) +
      2*Run.links n bins + 2 := by
  have g := (equal_blocks (Pair.joins n)).1
  have low := Isolated.retained h.base.toReady h.large (g.lo a) (g.hi a) z hv
  have u := bound (C:=C) (D:=D) (P:=P) h.flank.grid z (Isolated.lost X k)
    (by intros; unfold Isolated.lost; split <;> norm_num) (by
      intro pre l i j r post eq loss tiny high left right safe
      have clean : Retain.clean k X (l,X i) (X i,X j) (X j,r) := by
        by_contra hn
        simp [Isolated.lost,hn] at loss
      subst bins
      exact h.flank.retained h.depth h.regular (h.window z) z hv clean tiny high
        h.level left right safe)
  rw [Isolated.lost_eq] at u
  linarith

theorem Ready.priced (h : Ready X E D C P W)
    (z : Chain X (pathCap n W) (start a) (stop a) m s bins)
    (hw : 600 ≤ W) (hp : 8000000*p ≤ W^3*Pair.center n)
    (win : (menu X (pathCap n W) start stop).best p a = ((m:ℝ),s)) :
    tally bins (miss h.flank.grid D C P X a) ≤
      3*tally bins (LongGrid.bad X) + 3*tally bins (bill X E D C P) +
      2*Run.links n bins + 2 := by
  have g := (equal_blocks (Pair.joins n)).1
  have low := Isolated.winner h.base.toReady h.large (g.lo a) (g.hi a) z hw hp
    (Bisect.priced_menu win)
  have u := bound (C:=C) (D:=D) (P:=P) h.flank.grid z (fun _ _ _ => 0)
    (by intros; exact le_rfl) (by
      intro pre l i j r post eq _ tiny high left right safe
      subst bins
      exact h.flank.winner h.depth h.regular (h.window z) h.base.grid hw hp z win
        tiny high h.level left right safe)
  rw [Isolated.zero] at u
  linarith


abbrev Block (n : ℕ) := Fin (Pair.joins n+1)

variable {q : Block n → ℕ} {t : Block n → List Edge} {ε : ℝ}

def Near (X : Sample n) (W p ε : ℝ) (q : Block n → ℕ) (t : Block n → List Edge) :=
  (menu X (pathCap n W) (start (m:=Pair.joins n)) stop).W p ≤
    (∑ i, tally (t i) (gain X))-p*(↑(∑ i, q i : ℕ))+ε

def Selected (X : Sample n) (W p ε : ℝ) (q : Block n → ℕ) (t : Block n → List Edge) :=
  (∃ k, Valid (mle n k X) X ∧ (∑ i, Retain.damage k X (t i)) ≤ 12*Pair.joins n ∧
    Near X W p ε q t) ∨
  (ε = 0 ∧ ∀ i, (menu X (pathCap n W) start stop).best p i =
    ((q i:ℝ),tally (t i) (gain X)))

theorem near (sel : Selected X W p ε q t) : Near X W p ε q t := by
  rcases sel with ⟨_,_,_,h⟩|⟨rfl,win⟩
  · exact h
  unfold Near Menu.W Menu.value
  simp_rw [win,Menu.net]
  simp only [Finset.sum_sub_distrib,← Finset.mul_sum,Nat.cast_sum,add_zero,le_refl]

theorem Ready.total (h : Ready X E D C P W)
    (paths : ∀ i, Chain X (pathCap n W) (start i) (stop i) (q i)
      (tally (t i) (gain X)) (t i))
    (hw : 600 ≤ W) (hp : 8000000*p ≤ W^3*Pair.center n)
    (sel : Selected X W p ε q t) :
    ∑ i, tally (t i) (miss h.flank.grid D C P X i) ≤ 24*Pair.joins n +
      3*(scale n/(log n)^10) + 3*(∑ i, tally (t i) (bill X E D C P)) +
      2*(∑ i, Run.links n (t i)) + 2*((Pair.joins n:ℝ)+1) := by
  have hl := h.base.long paths
  rcases sel with ⟨_,hv,hd,_⟩|⟨_,win⟩
  · apply le_trans (Finset.sum_le_sum (fun i _ => h.fitted (paths i) hv))
    simp only [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,
      Block,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
    linarith
  apply le_trans (Finset.sum_le_sum (fun i _ => h.priced (paths i) hw hp (win i)))
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,
    Block,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  linarith [Nat.cast_nonneg (α:=ℝ) (Pair.joins n)]

omit [NeZero n] in
theorem across (paths : ∀ i, Chain X K (start i) (stop i) (q i)
    (tally (t i) (gain X)) (t i)) :
    ∑ i, tally (t i) (bill X E D C P) ≤ (∑ i, tally (t i) (Sharp.bad X C D)) +
      Insert.total (excluded n E D C P) X := by
  have g := (equal_blocks (Pair.joins n)).1
  simp_rw [path (paths _)]
  rw [Finset.sum_add_distrib,Variation.telescope g.adj,g.first,g.last]
  exact add_le_add le_rfl (last _ _ _ _ _)


def budget (n m : ℕ) (ε : ℝ) :=
  let j := (Pair.joins n:ℝ)
  24*j + 3*(scale n/(log n)^10) + 3*(scale n/(log n)^10 + 4*(scale n/size n 4)) +
    2*(m*(3*(scale n/(log n)^10) + 4*(scale n/log n) + 9*(j+1) + 4*ε)) + 2*(j+1)

open MeasureTheory

variable {V M γ : ℝ}

omit [NeZero n] in
theorem uniform (hV : 1 ≤ V) (hW : 20000*V ≤ W) (hM : 0 < M) (hg : 0 < γ)
    (hC : 221200 ≤ C) (hD : C + 29 ≤ D) (hE : C + 5*D + 21 ≤ E)
    (hP : C + 2*E + 8*D + 25 ≤ P) :
    ∃ m : ℕ, 0 < m ∧ ∀ᶠ n : ℕ in atTop,
      ∃ (g : Scale n E) (F : Set (Sample n)), MeasurableSet F ∧
        (iid n).real F ≤ 693766/(log n)^4 ∧
        ∀ [NeZero n], ∀ X ∉ F, Pair.Ready X W →
          ∀ p ∈ MergePrice.mesh n V W M γ, ∀ (q : Block n → ℕ) (t : Block n → List Edge) (ε : ℝ),
          (∀ i, Chain X (pathCap n W) (start i) (stop i) (q i)
            (tally (t i) (gain X)) (t i)) →
          Selected X W p ε q t →
          ∑ i, tally (t i) (miss g D C P X i) ≤ budget n m ε := by
  obtain ⟨m,hm,hr⟩ := Run.uniform hV hW hM hg
  refine ⟨m,hm,?_⟩
  filter_upwards [hr,Isolated.event (by linarith : 1 ≤ W),Sharp.uniform hD,
    flanks (by omega : 2 ≤ E) P,price_level C P] with n hrun hi hs hf hl
  obtain ⟨R,hR,pr,ar⟩ := hrun
  obtain ⟨I,hI,pi,ai⟩ := hi
  obtain ⟨S,hS,ps,ascan⟩ := hs
  let T := {X | 4*(scale n / size n 4) ≤ Insert.total (excluded n E D C P) X}
  let U := toMeasurable (iid n) T
  have pu : (iid n).real U ≤ 693760 / (log n)^4 := by
    unfold U
    rw [Measure.real_def,measure_toMeasurable]
    exact hf.grid.excluded_tail hE hP
  refine ⟨hf.grid,R ∪ I ∪ S ∪ U,((hR.union hI).union hS).union
    (measurableSet_toMeasurable _ _),?_,?_⟩
  · apply (measureReal_union_le _ _).trans
    refine (add_le_add ((measureReal_union_le _ _).trans
      (add_le_add ((measureReal_union_le _ _).trans (add_le_add pr pi)) ps)) pu).trans_eq ?_
    ring
  intro inst X hx ready p hp q t ε paths sel
  have h : Ready X E D C P W :=
    ⟨ai X (fun a => hx (.inl (.inl (.inr a)))) ready,hf,ready.2.regular,hC,by omega,hl⟩
  have hu : Insert.total (excluded n E D C P) X ≤ 4*(scale n / size n 4) :=
    le_of_not_ge (fun he => hx (.inr (subset_toMeasurable (iid n) T he)))
  have ht := ascan X (fun a => hx (.inl (.inr a))) h.base.scan (Pair.joins n) _ q _ t paths
  have hb := (across (E:=E) (P:=P) (C:=C) (D:=D) paths).trans (add_le_add ht hu)
  have hr' := ar X (fun a => hx (.inl (.inl (.inl a)))) ready p hp (Pair.joins n)
    q t ε paths (near sel)
  obtain ⟨hw,hp'⟩ := MergePrice.range hV hW hf.grid.base hp
  apply (h.total paths hw hp' sel).trans
  unfold budget
  exact add_le_add (add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hb (by norm_num))) (mul_le_mul_of_nonneg_left hr' (by norm_num))) le_rfl


omit [NeZero n] in
theorem rate (m : ℕ) : ∀ᶠ n : ℕ in atTop, ∀ ε : ℝ, ε ≤ scale n/log n →
    budget n m ε ≤ (50 + 40*m)*(scale n/log n) := by
  have v := ((Growth.block_lower.mul (Growth.logPower 1)).mul Growth.invScale).vanish
    (by norm_num)
  filter_upwards [sizes,v.eventually (ge_mem_nhds zero_lt_one)] with n hs hv
  intro ε he
  have hn := hs.pos
  have hl : 1 ≤ log n := by linarith [hs.logLarge]
  have hlog : 0 < log n := by linarith
  have hd : 0 < scale n := by unfold scale root factor; positivity
  change (Broad.block n)⁻¹ * (log n)^1 * (scale n)⁻¹ ≤ 1 at hv
  simp only [Broad.block,Pair.width,one_div,inv_inv,pow_one,← div_eq_mul_inv] at hv
  have hj : (Pair.joins n:ℝ)+1 ≤ scale n/log n := by
    rw [le_div_iff₀ hlog]
    simpa using (div_le_iff₀ hd).mp hv
  have h4 : scale n / size n 4 ≤ scale n / log n :=
    div_le_div_of_nonneg_left hd.le hlog (le_self_pow₀ hl (by decide : (4:ℕ) ≠ 0))
  have h10 : scale n / (log n)^10 ≤ scale n / log n :=
    div_le_div_of_nonneg_left hd.le hlog (le_self_pow₀ hl (by decide))
  have ht : 3*(scale n/(log n)^10) + 4*(scale n/log n) +
      9*((Pair.joins n:ℝ)+1) + 4*ε ≤ 20*(scale n/log n) := by linarith
  unfold budget
  linarith [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α:=ℝ) m),
    show 0 < scale n/log n by positivity]

end Activation
end OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation.Width.Short
