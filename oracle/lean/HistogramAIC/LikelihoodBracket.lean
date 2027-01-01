module
public import HistogramAIC.LikelihoodBoundary
import Mathlib.Tactic

/-! Endpoint tests for histogram prices.
See oracle/notes/likelihood-count.md, "Concentration on the price mesh in Lean". -/
open Set MeasureTheory
noncomputable section
@[expose] public section
namespace OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment

variable {n m K k : ℕ} {X : Sample n} {l r v C d a : ℝ}
  {L R : Fin (m+1) → ℝ}

/-- Greedily take widths in (d,5d/4] until the remainder fits in one bin. -/
theorem coarse (hd : 0 < d) (hw : 1/(n:ℝ) ≤ d/4)
    (dense : ∀ x : ℝ, 0 ≤ x → x+d/4 ≤ 1 → ∃ i, X i ∈ Ioc x (x+d/4))
    (small : ∀ {x y}, l ≤ x → y ≤ r → y-x ≤ 2*d → cap X K x y)
    (lo : 0 ≤ l) (hi : r ≤ 1) (wide : d/2 ≤ r-l) :
    ∃ u t, Seg X (cap X K) (gain X) l r u t ∧ (u:ℝ) ≤ (r-l)/d+1 := by
  suffices ∀ z : ℕ, ∀ x : ℝ, l ≤ x → d/2 ≤ r-x → r-x ≤ z*d →
      ∃ u t, Seg X (cap X K) (gain X) x r u t ∧ (u:ℝ) ≤ (r-x)/d+1 by
    obtain ⟨z,hz⟩ := exists_nat_ge ((r-l)/d)
    exact this z l le_rfl wide ((div_le_iff₀ hd).mp hz)
  intro z
  induction z with
  | zero => intro x _ hx h; push_cast at h; linarith
  | succ z ih =>
    intro x hx hlen hz
    by_cases h : r-x ≤ 2*d
    · obtain ⟨i,hi'⟩ := dense x (by linarith) (by linarith)
      have e : Bin X x r := ⟨by linarith,i,hi'.1,by linarith [hi'.2]⟩
      exact ⟨_,_,.single e (small hx le_rfl h),by
        simp only [Nat.cast_one]; linarith [div_nonneg (show 0 ≤ r-x by linarith) hd.le]⟩
    obtain ⟨i,hi'⟩ := dense (x+d) (by linarith) (by linarith)
    have h1 := hi'.1
    have h2 := hi'.2
    push_cast at hz
    obtain ⟨u,t,p,hu⟩ := ih (X i) (by linarith) (by linarith) (by linarith)
    have e : Bin X x (X i) := ⟨by linarith,i,by linarith,le_rfl⟩
    refine ⟨_,_,.cons e (small hx (by linarith) (by linarith)) ⟨i,rfl⟩ p,?_⟩
    push_cast
    have ht := (le_div_iff₀ hd).mp (show (u:ℝ)-1 ≤ (r-X i)/d by linarith)
    have : (u:ℝ) ≤ (r-x)/d := (le_div_iff₀ hd).mpr (by linarith)
    linarith

/-- Disjoint pairs of touching bins, with an observation at each common cut.
The score adds just the positive excess above the affine allowance. -/
inductive Pack (X : Sample n) (K : ℕ) (ok : ℝ → Prop) (a b : ℝ) : ℝ → ℝ → ℝ → Prop
  | empty {x y} : x ≤ y → Pack X K ok a b x y 0
  | add {x y z l r t} : l ≤ x → ok x → ok z → Bin X x y → Bin X y z →
      cap X K x y → cap X K y z → (∃ i, X i = y) →
      Pack X K ok a b z r t →
      Pack X K ok a b l r (max 0 (gain X x y + gain X y z - 2*a + b*(z-x)) + t)

variable {b : ℝ}

theorem Seg.upper (p : Seg X (cap X K) (gain X) l r k v)
    (bd : ∀ {x y}, Bin X x y → cap X K x y → |gain X x y| ≤ C) :
    |v| ≤ C*k := by
  induction p with
  | single e h => simpa using bd e h
  | cons e h _ _ ih =>
    push_cast
    exact (abs_add_le _ _).trans (by linarith [bd e h])

def allowed (X : Sample n) (l r x : ℝ) := x = l ∨ x = r ∨ ∃ i, X i = x

theorem Seg.paired {ok : ℝ → Prop} (p : Seg X (cap X K) (gain X) l r k v)
    (hl : ok l) (hr : ok r) (obs : ∀ {x}, (∃ i, X i = x) → ok x) (hC : 0 ≤ C)
    (last : ∀ {x}, l ≤ x → ok x → Bin X x r → cap X K x r → gain X x r ≤ a-b*(r-x)+C) :
    ∃ t, Pack X K ok a b l r t ∧ v ≤ a*k - b*(r-l) + t + C := by
  induction k using Nat.strong_induction_on generalizing l v with
  | ind k ih =>
    cases p with
    | single e h =>
      refine ⟨_,.empty e.lt.le,?_⟩
      push_cast
      linarith [last le_rfl hl e h]
    | @cons x y z j s e h cut t =>
      cases t with
      | single f g =>
        refine ⟨_,.add le_rfl hl hr e f h g cut (.empty le_rfl),?_⟩
        push_cast
        linarith [le_max_right (0:ℝ) (gain X l y + gain X y r - 2*a + b*(r-l))]
      | @cons _ u _ i w f g cu q =>
        have hx := e.lt.le.trans f.lt.le
        obtain ⟨t,pack,ht⟩ := ih i (by omega) q (obs cu) (fun ht => last (hx.trans ht))
        refine ⟨_,.add le_rfl hl (obs cu) e f h g cut pack,?_⟩
        push_cast
        linarith [le_max_right (0:ℝ) (gain X l y + gain X y u - 2*a + b*(u-l))]

variable {N p P B T δ E A : ℝ} {s : Finset ℝ}

/-- Only the sum of pair charges enters the comparison at the low price. -/
def BiasScan (X : Sample n) (L R : Fin (m+1) → ℝ) (K : ℕ) (a b E : ℝ) : Prop :=
  ∃ D : Fin (m+1) → ℝ, (∑ i, D i) ≤ ↑(m+1:ℕ)*E ∧
    ∀ i, (∀ t, Pack X K (allowed X (L i) (R i)) a b (L i) (R i) t → t ≤ D i) ∧
      ∀ {x}, L i ≤ x → allowed X (L i) (R i) x → Bin X x (R i) → cap X K x (R i) →
        gain X x (R i) ≤ a-b*(R i-x)+E

/-- All tests concern individual intervals, adjacent pairs, and numerical
budgets. The two scans need not use the same slope or potential. -/
structure Tests (X : Sample n) (L R : Fin (m+1) → ℝ) (K : ℕ)
    (C d N p P B T a b E A : ℝ) : Prop where
  grid : Grid.Ok L R
  mass : ∀ i, 6*K < binCount X (L i) (R i)
  nonneg : 0 ≤ C
  bd : ∀ {x y}, Bin X x y → cap X (2*K) x y → |gain X x y| ≤ C
  pos : 0 < d
  width : 1/(n:ℝ) ≤ d/4
  dense : ∀ x : ℝ, 0 ≤ x → x+d/4 ≤ 1 → ∃ i, X i ∈ Ioc x (x+d/4)
  small : ∀ {x y}, 0 ≤ x → y ≤ 1 → y-x ≤ 2*d → cap X (2*K) x y
  wide : ∀ i, d/2 ≤ R i-L i
  size : ∀ i, (R i-L i)/d+1 ≤ N
  low : 0 ≤ p
  high : C < P
  cheap : A < p
  slope : p ≤ a
  error : 0 ≤ E
  localScan : ∀ i, ∀ t, Pack X (2*K) (allowed X (L i) (R i)) A 0 (L i) (R i) t →
    t+C+|A|+(C+p)*N ≤ (p-A)*B
  biasScan : BiasScan X L R (2*K) a b E
  right : (↑(m+1:ℕ))*((C+P)*N) ≤ (P-C)*T

variable (g : Tests X L R K C d N p P B T a b E A)
include g

theorem Tests.trial (i : Fin (m+1)) {q : ℝ} (hq : 0 ≤ q) :
    let w := (menu X (2*K) L R).best q i
    (∃ j : ℕ, w.1 = (j:ℝ) ∧ Seg X (cap X (2*K)) (gain X) (L i) (R i) j w.2) ∧
    -(C+q)*N ≤ w.2-q*w.1 := by
  obtain ⟨u,t,f,hu⟩ := coarse g.pos g.width g.dense
    (fun hx hy => g.small ((g.grid.lo i).trans hx) (hy.trans (g.grid.hi i)))
    (g.grid.lo i) (g.grid.hi i) (g.wide i)
  have h : ((u:ℝ),t) ∈ choices X (2*K) (gain X) (L i) (R i) :=
    mem_choices.mpr ⟨u,rfl,f⟩
  have hn : (choices X (2*K) (gain X) (L i) (R i)).Nonempty := ⟨_,h⟩
  refine ⟨f.winner q,le_trans ?_ (((menu X (2*K) L R).wins q i).2 ((u:ℝ),t)
    (by simpa only [menu,ite_eq_left hn] using h))⟩
  change -(C+q)*N ≤ t-q*u
  linarith [(abs_le.mp (f.upper g.bd)).1,
    mul_le_mul_of_nonneg_left (hu.trans (g.size i)) (add_nonneg g.nonneg hq)]

theorem Tests.cap_best (i : Fin (m+1)) :
    ((menu X (2*K) L R).best p i).1 ≤ B := by
  obtain ⟨⟨j,hj,f⟩,ht⟩ := g.trial i g.low
  obtain ⟨t,pack,hs⟩ := f.paired (a:=A) (b:=0) (ok:=allowed X (L i) (R i))
    (.inl rfl) (.inr (.inl rfl)) (fun c => .inr (.inr c)) (add_nonneg g.nonneg (abs_nonneg A)) (by
    intro x _ _ e h
    linarith [(abs_le.mp (g.bd e h)).2,neg_le_abs A])
  apply le_of_mul_le_mul_left _ (sub_pos.mpr g.cheap)
  rw [hj] at ht ⊢
  linarith [g.localScan i t pack]

theorem Tests.high_count :
    Menu.total ((menu X (2*K) L R).best P) ≤ T := by
  apply le_of_mul_le_mul_left _ (sub_pos.mpr g.high)
  rw [Menu.total,Finset.mul_sum]
  refine le_trans ?_ g.right
  conv_rhs => rw [← nsmul_eq_mul,← Fintype.card_fin (m+1),← Finset.card_univ,← Finset.sum_const]
  apply Finset.sum_le_sum
  intro i _
  obtain ⟨⟨j,hj,f⟩,ht⟩ := g.trial i (g.nonneg.trans g.high.le)
  rw [hj] at ht ⊢
  linarith [(abs_le.mp (f.upper g.bd)).2]

theorem Tests.bias_bound :
    let M := menu X (2*K) L R
    M.W p ≤ (a-p)*Menu.total (M.best p)-b + ↑(m+1:ℕ)*(2*E) := by
  let M := menu X (2*K) L R
  obtain ⟨D,hD,scanD⟩ := g.biasScan
  have ht (i : Fin (m+1)) : Menu.net p (M.best p i) ≤
      (a-p)*(M.best p i).1-b*(R i-L i)+(D i+E) := by
    obtain ⟨⟨j,hj,f⟩,_⟩ := g.trial i g.low
    obtain ⟨scan,hl⟩ := scanD i
    obtain ⟨t,pack,hs⟩ := f.paired (ok:=allowed X (L i) (R i))
      (.inl rfl) (.inr (.inl rfl)) (fun c => .inr (.inr c)) g.error hl
    unfold Menu.net M
    rw [hj]
    linarith [scan t pack]
  have h := Finset.sum_le_sum (s:=Finset.univ) fun i _ => ht i
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum,
    g.grid.widths,mul_one,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  exact h.trans (by change _ ≤ (a-p)*(∑ i, (M.best p i).1)-b+↑(m+1:ℕ)*(2*E); linarith only [hD])

/-- The trial may have any count. Its score is tested before splitting. -/
theorem Tests.low_count (trial : Seg X (cap X K) (gain X) 0 1 k v)
    (beats : (a-p)*T-b+↑(m+1:ℕ)*(2*E) < v-p*k-5*m*C) :
    T ≤ Menu.total ((menu X (2*K) L R).best p) := by
  have strict (i) : L i < R i := by linarith [g.pos,g.wide i]
  rw [← g.grid.first,← g.grid.last] at trial
  obtain ⟨u,t,f,hu,ht⟩ := split_blocks trial g.grid.adj strict g.mass g.nonneg g.bd
  have hc : (↑(∑ i, u i : ℕ):ℝ) + m = k := by exact_mod_cast hu
  by_contra! h
  have hl := mul_le_mul_of_nonneg_left h.le (sub_nonneg.mpr g.slope)
  have hb := g.bias_bound
  dsimp only at hb
  have hp := mul_le_mul_of_nonneg_left
    (show (↑(∑ i, u i : ℕ):ℝ) ≤ k by linarith [Nat.cast_nonneg (α:=ℝ) m]) g.low
  linarith [below_max f p]

theorem Tests.bracket (trial : Seg X (cap X K) (gain X) 0 1 k v)
    (beats : (a-p)*T-b+↑(m+1:ℕ)*(2*E) < v-p*k-5*m*C)
    (hp : p ∈ s) (hP : P ∈ s) (least : ∀ q ∈ s, p ≤ q)
    (spacing : ∀ q ∈ s, ∀ t ∈ s, q < t → (∀ z ∈ s, q < z → t ≤ z) → t-q ≤ δ)
    (step : 0 ≤ δ) : (menu X (2*K) L R).Bracket s T B δ := by
  have hn (q : ℝ) (hq : 0 ≤ q) (i : Fin (m+1)) :
      0 ≤ ((menu X (2*K) L R).best q i).1 := by
    obtain ⟨j,hj,_⟩ := (g.trial i hq).1
    rw [hj]
    positivity
  refine ⟨⟨p,hp,g.low_count trial beats⟩,⟨P,hP,g.high_count⟩,spacing,?_,
    (hn p g.low 0).trans (g.cap_best 0),step⟩
  intro q hq i
  refine ⟨hn q (g.low.trans (least q hq)) i,?_⟩
  rcases (least q hq).eq_or_lt with e|e
  · rw [← e]
    exact g.cap_best i
  exact ((menu X (2*K) L R).monotone_count e i).trans (g.cap_best i)

omit g

def prices (p P δ : ℝ) (M : ℕ) :=
  (Finset.range (M+1)).image fun i : ℕ => min P (p+(i:ℝ)*δ)

theorem prices_card (p P δ : ℝ) (M : ℕ) : (prices p P δ M).card ≤ M+1 :=
  Finset.card_image_le.trans (by simp)

theorem prices_bounds {M : ℕ} (hp : p ≤ P) (hd : 0 < δ)
    {q : ℝ} (hq : q ∈ prices p P δ M) : p ≤ q ∧ q ≤ P := by
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hq
  exact ⟨le_min hp (le_add_of_nonneg_right (by positivity)),min_le_left _ _⟩

include g in
theorem Tests.mesh {M : ℕ} (hp : p ≤ P) (hd : 0 < δ) (reach : P ≤ p+M*δ)
    (trial : Seg X (cap X K) (gain X) 0 1 k v)
    (beats : (a-p)*T-b+↑(m+1:ℕ)*(2*E) < v-p*k-5*m*C) :
    (menu X (2*K) L R).Bracket (prices p P δ M) T B δ := by
  apply g.bracket trial beats _ _ (fun _ h => (prices_bounds hp hd h).1) _ hd.le
  · exact Finset.mem_image.mpr ⟨0,by simp,by simp [min_eq_right hp]⟩
  · exact Finset.mem_image.mpr ⟨M,by simp,min_eq_left reach⟩
  · intro q hq t ht hqt next
    have hqP := hqt.trans_le (prices_bounds hp hd ht).2
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hq
    have hiP : p+(i:ℝ)*δ < P := by
      by_contra! h
      rw [min_eq_left h] at hqP
      exact lt_irrefl _ hqP
    rw [min_eq_right hiP.le] at next ⊢
    have hiM : i < M := by
      by_contra! h
      linarith [mul_le_mul_of_nonneg_right (show (M:ℝ) ≤ i by exact_mod_cast h) hd.le]
    have hu := next _ (Finset.mem_image.mpr ⟨i+1,Finset.mem_range.mpr (by omega),rfl⟩)
      (lt_min hiP (by push_cast; linarith))
    have hv := hu.trans (min_le_right _ _)
    push_cast at hv
    linarith

/-- One exceptional set suffices for every split and every coarse trial. -/
theorem dense_event (n : ℕ) [NeZero n] :
    ∃ F : Set (Sample n), MeasurableSet F ∧ (iid n).real F ≤ 1/(n:ℝ)^3 ∧
      ∀ X ∉ F, ∀ d : ℝ, Grid.radius n + 1/(n:ℝ) ≤ d/4 →
      ∀ x : ℝ, 0 ≤ x → x+d/4 ≤ 1 → ∃ i, X i ∈ Ioc x (x+d/4) := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have hr : 0 ≤ Grid.radius n := by unfold Grid.radius H; positivity
  by_cases h : Grid.radius n ≤ 1
  · let t := fun i : Fin n => min 1 (((i.val:ℝ)+1)/n + Grid.radius n)
    let E := fun i => Grid.emptyWindow n (Grid.radius n) (t i)
    refine ⟨⋃ i, E i,MeasurableSet.iUnion (fun i => Grid.meas_empty _ _ _),?_,?_⟩
    · have bound (i : Fin n) : (iid n).real (E i) ≤ 1/(n:ℝ)^4 :=
        Grid.empty_prob (le_min h (le_add_of_nonneg_left (by positivity))) (min_le_left _ _)
      refine (measureReal_iUnion_fintype_le E).trans
        ((Finset.sum_le_card_nsmul _ _ _ (fun i _ => bound i)).trans ?_)
      rw [Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      field_simp
      exact le_rfl
    intro X hx d hd x hl hu
    have hpos : 0 < 1/(n:ℝ) := by positivity
    have hx1 : x < 1 := by linarith
    let i : Fin n := ⟨⌊x*n⌋₊,Nat.floor_lt (mul_nonneg hl hn.le) |>.mpr (by nlinarith)⟩
    have hi : (i.val:ℝ) ≤ x*n := Nat.floor_le (mul_nonneg hl hn.le)
    have hi' : x*n < (i.val:ℝ)+1 := Nat.lt_floor_add_one _
    have h1 : x ≤ ((i.val:ℝ)+1)/n := (le_div_iff₀ hn).mpr hi'.le
    have h2 : ((i.val:ℝ)+1)/n ≤ x+1/n := by
      rw [add_div]
      exact add_le_add (div_le_iff₀ hn |>.mpr hi) le_rfl
    obtain ⟨j,hj⟩ := Grid.near_of_not_mem (show X ∉ E i from
      fun he => hx (mem_iUnion.mpr ⟨i,he⟩))
    have ht : t i = ((i.val:ℝ)+1)/n + Grid.radius n := min_eq_right (by linarith)
    rw [ht] at hj
    exact ⟨j,by linarith [hj.1],by linarith [hj.2]⟩
  · refine ⟨∅,MeasurableSet.empty,by simp,?_⟩
    intro X _ d hd x hl hu
    linarith [show 0 < 1/(n:ℝ) by positivity]

end OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment
