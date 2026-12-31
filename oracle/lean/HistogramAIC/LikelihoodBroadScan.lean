module
public import HistogramAIC.LikelihoodBroadPersist
import Mathlib.Tactic

/-! Initial bridge bounds from the interval deviance scan.
See oracle/notes/likelihood-count.md, "Concentration on the price mesh in Lean". -/
open Set Real Filter
open scoped Topology NNReal
noncomputable section
@[expose] public section
namespace OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation.Width.Broad

variable {n N m c k t : ℕ} {X : Sample n} {l r d : ℝ}

variable {J x y : ℝ}

structure Window (X : Sample n) (l r J : ℝ) : Prop where
  left : 0 ≤ l
  right : r ≤ 1
  wide : 1/(n:ℝ) ≤ r-l
  level : 0 ≤ J
  scan : ∀ u v, l ≤ u → v ≤ r → 1/(n:ℝ) ≤ v-u → Rate.excess X u v ≤ J

def error (k : ℕ) (J : ℝ) := 2*√J*√(k:ℝ) + 6*J + 4

def span (n k : ℕ) (J : ℝ) := 2*((k:ℝ)+error k J)/n

def noise (n k : ℕ) (J : ℝ) := 2*error k J/n

def value (X : Sample n) (l x : ℝ) := residual l n (binCount X l x) x

def centered (X : Sample n) (l r x : ℝ) := value X l x - (x-l)/(r-l)*value X l r

variable [NeZero n]

theorem Window.lt (w : Window X l r J) : l < r := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  linarith [w.wide,show 0 < 1/(n:ℝ) by positivity]

theorem Window.basic (w : Window X l r J) (hx : l ≤ x) (hy : y ≤ r)
    (hw : 1/(n:ℝ) ≤ y-x) :
    |(binCount X x y:ℝ)-Rate.mass n x y| ≤ 2*√J*√(binCount X x y:ℝ)+J := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have hxy : x < y := by linarith [show 0 < 1/(n:ℝ) by positivity]
  have hp : 0 < Rate.mass n x y := mul_pos hn (sub_pos.mpr
    (strictMonoOn_cdf ⟨w.left.trans hx,hxy.le.trans (hy.trans w.right)⟩
      ⟨(w.left.trans hx).trans hxy.le,hy.trans w.right⟩ hxy))
  exact Rate.dev_error (Nat.cast_nonneg _) hp le_rfl w.level (w.scan x y hx hy hw)

theorem Window.upper (w : Window X l r J) (hx : l ≤ x) (hy : y ≤ r)
    (hw : 1/(n:ℝ) ≤ y-x) :
    (binCount X x y:ℝ) ≤ 3*n*(y-x)+6*J := by
  have he := (abs_le.mp (w.basic hx hy hw)).2
  have hxy : x ≤ y := by linarith [show 0 ≤ 1/(n:ℝ) by positivity]
  have hu : cdf y-cdf x ≤ 3*(y-x)/2 := by unfold cdf; nlinarith [w.right]
  unfold Rate.mass at he
  nlinarith [mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α:=ℝ) n),
    sq_sqrt w.level,sq_sqrt (Nat.cast_nonneg (α:=ℝ) (binCount X x y)),
    sq_nonneg (2*√J-√(binCount X x y:ℝ))]

theorem Window.err (w : Window X l r J) (hx : l ≤ x) (hy : y ≤ r)
    (hxy : x ≤ y) (hc : binCount X x y ≤ k) :
    |Rate.mass n x y-(binCount X x y:ℝ)| ≤ error k J := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have hj := w.level
  unfold error
  by_cases hw : 1/(n:ℝ) ≤ y-x
  · rw [abs_sub_comm]
    apply (w.basic hx hy hw).trans
    linarith [mul_le_mul_of_nonneg_left (sqrt_le_sqrt (Nat.cast_le (α:=ℝ) |>.mpr hc))
      (show 0 ≤ 2*√J by positivity)]
  let u := min x (r-1/(n:ℝ))
  let v := u+1/(n:ℝ)
  have hu : l ≤ u := le_min hx (by linarith [w.wide])
  have hv : v ≤ r := by unfold v; linarith [min_le_right x (r-1/(n:ℝ))]
  have hv' : y ≤ v := by unfold v u; rw [min_def]; split <;> linarith
  have huv : v-u = 1/(n:ℝ) := by unfold v; ring
  have he := w.upper hu hv huv.ge
  rw [huv,show 3*(n:ℝ)*(1/n) = 3 by field_simp] at he
  have hb : binCount X x y ≤ binCount X u v := by
    rw [count_add X (show u ≤ x from min_le_left _ _) (hxy.trans hv'),count_add X hxy hv']
    omega
  have hm : 0 ≤ Rate.mass n x y := mul_nonneg hn.le (sub_nonneg.mpr
    (strictMonoOn_cdf.monotoneOn ⟨w.left.trans hx,hxy.trans (hy.trans w.right)⟩
      ⟨(w.left.trans hx).trans hxy,hy.trans w.right⟩ hxy))
  have hmass : Rate.mass n x y ≤ 2 := by
    have hu' : cdf y-cdf x ≤ 2*(y-x) := by unfold cdf; nlinarith [w.right]
    unfold Rate.mass
    linarith [mul_le_mul_of_nonneg_left hu' hn.le,(lt_div_iff₀ hn).mp (lt_of_not_ge hw)]
  have hp : 0 ≤ 2*√J*√(k:ℝ) := by positivity
  exact abs_le.mpr ⟨by linarith [Nat.cast_le (α:=ℝ) |>.mpr hb],
    by linarith [Nat.cast_nonneg (α:=ℝ) (binCount X x y)]⟩


theorem Window.length (w : Window X l r J) (hx : l ≤ x) (hy : y ≤ r)
    (hxy : x ≤ y) (hc : binCount X x y ≤ k) : y-x ≤ span n k J := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have he := (abs_le.mp (w.err hx hy hxy hc)).2
  have hl : (y-x)/2 ≤ cdf y-cdf x := by unfold cdf; nlinarith [w.left]
  unfold Rate.mass at he
  apply (le_div_iff₀ hn).mpr
  linarith [mul_le_mul_of_nonneg_left hl hn.le,Nat.cast_le (α:=ℝ) |>.mpr hc]

theorem Window.val_le (w : Window X l r J) (hx : x ∈ Icc l r)
    (hc : binCount X l r ≤ c) : |value X l x| ≤ noise n c J := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have he := w.err le_rfl hx.2 hx.1 (show binCount X l x ≤ c by
    rw [count_add X hx.1 hx.2] at hc; omega)
  have hp : 1/2 ≤ density x := by unfold density; linarith [hx.1,w.left]
  have eq := congrArg abs (residual_eq (n:=n) (binCount X l x) l (w.left.trans hx.1))
  rw [abs_mul,abs_of_pos hn,abs_div,abs_of_pos (by linarith : 0 < density x)] at eq
  unfold value noise
  rw [le_div_iff₀ hn,mul_comm,eq,div_le_iff₀ (by linarith : 0 < density x)]
  linarith [mul_le_mul_of_nonneg_left hp ((abs_nonneg _).trans he)]

theorem Window.center_le (w : Window X l r J) (hx : x ∈ Icc l r)
    (hc : binCount X l r ≤ c) : |centered X l r x| ≤ 2*noise n c J := by
  have hp := sub_pos.mpr w.lt
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_of_nonneg (div_nonneg (sub_nonneg.mpr hx.1) hp.le)]
  have he : (x-l)/(r-l) ≤ 1 := (div_le_one hp).mpr (by linarith [hx.2])
  linarith [w.val_le hx hc,w.val_le ⟨w.lt.le,le_rfl⟩ hc,
    mul_le_of_le_one_left (abs_nonneg (value X l r)) he]

def bridgeBudget (n c k : ℕ) (J L : ℝ) :=
  noise n k J + (2*noise n c J + noise n c J/L)*span n k J

theorem Window.increment (w : Window X l r J) (hx : l ≤ x) (hy : y ≤ r)
    (hxy : x ≤ y) (hc : binCount X l r ≤ c) (hk : binCount X x y ≤ k) :
    |centered X l r y-centered X l r x| ≤ bridgeBudget n c k J (r-l) := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have hp := sub_pos.mpr w.lt
  have hw := sub_nonneg.mpr hxy
  have he := w.err hx hy hxy hk
  have hv := w.val_le ⟨hx,hxy.trans hy⟩ hc
  have hv' := w.val_le ⟨w.lt.le,le_rfl⟩ hc
  have hd : 1/2 ≤ density y := by unfold density; linarith [w.left]
  have eq : (value X l y-value X l x)*density y =
      (Rate.mass n x y-binCount X x y)/n - value X l x*(y-x) := by
    have a := residual_mul n (binCount X l y) l (w.left.trans (hx.trans hxy))
    have b := residual_mul n (binCount X l x) l (w.left.trans hx)
    unfold value
    rw [sub_mul,a,show density y = density x+(y-x) by unfold density; ring,
      mul_add,b,count_add X hx hxy,Rate.mass]
    push_cast
    field_simp
    ring
  have bound : |value X l y-value X l x| ≤ noise n k J + 2*noise n c J*(y-x) := by
    have h := congrArg abs eq
    rw [abs_mul,abs_of_pos (by linarith : 0 < density y)] at h
    have H := h.trans_le (abs_sub _ _)
    rw [abs_div,abs_of_pos hn,abs_mul,abs_of_nonneg hw] at H
    rw [noise,mul_div_assoc]
    linarith [mul_le_mul_of_nonneg_left hd (abs_nonneg (value X l y-value X l x)),
      div_le_div_of_nonneg_right he hn.le,mul_le_mul_of_nonneg_right hv hw]
  rw [show centered X l r y-centered X l r x =
    (value X l y-value X l x) - value X l r/(r-l)*(y-x) by unfold centered; ring]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_div,abs_of_pos hp,abs_of_nonneg hw]
  have hu := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hv' hp.le) hw
  have hh := (abs_nonneg _).trans hv
  unfold bridgeBudget
  linarith [mul_le_mul_of_nonneg_left (w.length hx hy hxy hk)
    (show 0 ≤ 2*noise n c J+noise n c J/(r-l) by positivity)]


omit [NeZero n] in
theorem centered_left (X : Sample n) (l r : ℝ) : centered X l r l = 0 := by
  have hz : binCount X l l = 0 := by simp [binCount]
  simp [centered,value,residual,hz]

omit [NeZero n] in
theorem centered_right (X : Sample n) (hlr : l < r) : centered X l r r = 0 := by
  simp [centered, (sub_pos.mpr hlr).ne']

section Ranks
variable (ord : Ordered X l) (hm : 0 < m)
  (strict : ∀ a b, a < b → X b ≤ r → X a < X b)

include ord hm strict

omit [NeZero n] in
theorem bridge_centered (a : Fin (splits (binCount X l r) m c)) :
    let p := plan n (binCount X l r) m c
    bridge p l r X a = centered X l r (atNode l r X (p.boundary a)) := by
  dsimp only [bridge,centered,value]
  rw [ord.boundary_count hm strict a]
  rfl

omit [NeZero n] in
theorem lower_boundary (a : Fin (splits (binCount X l r) m c + 1)) :
    let p := plan n (binCount X l r) m c
    let x := pos X l r p.count (a.val*m)
    binCount X l x = a.val*m ∧
      Fin.cons (α:=fun _ : Fin (splits (binCount X l r) m c+1) => ℝ) 0
        (bridge p l r X) a = centered X l r x := by
  induction a using Fin.cases with
  | zero =>
    have hz : binCount X l l = 0 := by simp [binCount]
    simp [pos,vertex,atNode,hz,centered_left]
  | succ a =>
    rw [show (a.succ).val = a.val+1 by rfl]
    exact ⟨ord.boundary_count hm strict a,
      (Fin.cons_succ ..).trans (bridge_centered ord hm strict a)⟩

omit [NeZero n] in
theorem group_right
    (hlr : l < r) (hc : binCount X l r ≤ c) (hx : x ≤ r)
    (a : Fin (splits (binCount X l r) m c+1))
    (hi : ∀ i : Fin (splits (binCount X l r) m c+1), a < i →
      x ≤ pos X l r (binCount X l r) (i.val*m)) :
    let p := plan n (binCount X l r) m c
    ∃ y, x ≤ y ∧ y ≤ r ∧ binCount X l y ≤ a.val*m+2*m ∧
      Fin.snoc (α:=fun _ : Fin (splits (binCount X l r) m c+1) => ℝ)
        (bridge p l r X) 0 a = centered X l r y := by
  induction a using Fin.lastCases with
  | last =>
    refine ⟨r,hx,le_rfl,?_,?_⟩
    · have he : splits (binCount X l r) m c = (binCount X l r+1)/m-1 := by simp [splits,hc]
      have hb := (Nat.div_lt_iff_lt_mul hm).mp
        (show (binCount X l r+1)/m < splits (binCount X l r) m c+2 by omega)
      rw [Nat.add_mul] at hb
      simpa using (show binCount X l r ≤ splits (binCount X l r) m c*m+2*m by omega)
    rw [Fin.snoc_last,centered_right X hlr]
  | cast a =>
    let p := plan n (binCount X l r) m c
    let y := atNode l r X (p.boundary a)
    have he : binCount X l y = (a.val+1)*m := ord.boundary_count hm strict a
    refine ⟨y,hi a.succ (Nat.lt_succ_self _),(node_mem hlr.le X _).2,?_,?_⟩
    · rw [he,Nat.add_mul,one_mul,Fin.val_castSucc]; omega
    rw [Fin.snoc_castSucc]
    exact bridge_centered ord hm strict a

omit [NeZero n] in
theorem upper_boundary (hlr : l < r) (hc : binCount X l r ≤ c)
    (a : Fin (splits (binCount X l r) m c + 1)) :
    let p := plan n (binCount X l r) m c
    let x := pos X l r p.count (a.val*m)
    ∃ y, x ≤ y ∧ y ≤ r ∧ binCount X l y ≤ a.val*m+2*m ∧
      Fin.snoc (α:=fun _ : Fin (splits (binCount X l r) m c+1) => ℝ)
        (bridge p l r X) 0 a = centered X l r y := by
  apply group_right ord hm strict hlr hc (node_mem hlr.le X _).2 a
  intro i hi
  exact pos_mono hlr.le ord.mono _ (Nat.mul_le_mul_right m hi.le)

theorem Window.initial (w : Window X l r J) (hc : binCount X l r ≤ c)
    (small : noise n c J ≤ r-l) :
    Initial (plan n (binCount X l r) m c) X l r (2*noise n c J)
      (bridgeBudget n c (2*m) J (r-l)) := by
  let p := plan n (binCount X l r) m c
  have he := w.val_le ⟨w.lt.le,le_rfl⟩ hc
  have hp := (abs_nonneg _).trans he
  refine ⟨w.left,w.right,by positivity,?_,?_,?_,?_⟩
  · change |value X l r/(r-l)| ≤ 1
    rw [abs_div,abs_of_pos (sub_pos.mpr w.lt)]
    exact (div_le_one (sub_pos.mpr w.lt)).mpr (he.trans small)
  · intro j
    have hb := w.val_le (node_mem w.lt.le X (p.boundary j)) hc
    unfold value at hb
    have ha : binCount X l (atNode l r X (p.boundary j)) = p.rank j :=
      ord.boundary_count hm strict j
    rw [ha] at hb
    exact hb.trans (by linarith [w.left,w.right])
  · intro j
    rw [bridge_centered ord hm strict j]
    exact w.center_le (node_mem w.lt.le X _) hc
  intro a
  obtain ⟨hx,ha⟩ := lower_boundary ord hm strict a
  obtain ⟨y,hxy,hy,hs,hb⟩ := upper_boundary ord hm strict w.lt hc a
  unfold delta
  rw [ha,hb]
  have hl := (node_mem w.lt.le X (vertex n p.count (a.val*m))).1
  apply w.increment hl hy hxy hc
  rw [count_add X hl hxy] at hs
  change binCount X l (atNode l r X (vertex n p.count (a.val*m))) = a.val*m at hx
  rw [hx] at hs
  exact Nat.le_of_add_le_add_left hs

end Ranks


open PoissonGrid
variable {j : ℕ} {i : Fin (j+1)}

omit [NeZero n] in
theorem decode_window (scan : Rate.Scan X n J) (hj : 0 ≤ J)
    (wide : 1/(n:ℝ) ≤ stop i-start i) :
    Window (decode n (record i (draw n X))) (start i) (stop i) J := by
  have hl := (equal_blocks j).1.lo i
  have hr := (equal_blocks j).1.hi i
  refine ⟨hl,hr,wide,hj,?_⟩
  intro u v hu hv h
  unfold Rate.excess
  rw [(decode_match i X).count hu hv]
  exact scan (hl.trans hu) (hv.trans hr) h (count_le X u v)

omit [NeZero n] in
theorem decode_strict (reg : Rate.Regular X) (i : Fin (j+1)) :
    let Y := decode n (record i (draw n X))
    ∀ a b, a < b → Y b ≤ stop i → Y a < Y b := by
  let Y := decode n (record i (draw n X))
  have ho : Ordered Y (start i) := decoded n i _
  have he : Match i Y X := decode_match i X
  obtain ⟨σ,hσ⟩ := he
  have strict (a b : Fin n) (hab : a < b) (hy : Y b ≤ stop i) : Y a < Y b := by
    apply lt_of_le_of_ne (ho.mono hab.le)
    intro eq
    have ha := hσ a (.inl ⟨ho.left a,eq.trans_le hy⟩)
    have hz := hσ b (.inl ⟨ho.left b,hy⟩)
    exact hab.ne (σ.injective (reg.inj (ha.symm.trans (eq.trans hz))))
  exact strict

theorem decode_initial (scan : Rate.Scan X n J) (reg : Rate.Regular X)
    (hj : 0 ≤ J) (hm : 0 < m) (wide : 1/(n:ℝ) ≤ stop i-start i)
    (hc : binCount X (start i) (stop i) ≤ c)
    (small : noise n c J ≤ stop i-start i) :
    let Y := decode n (record i (draw n X))
    Initial (plan n (binCount Y (start i) (stop i)) m c) Y (start i) (stop i)
      (2*noise n c J) (bridgeBudget n c (2*m) J (stop i-start i)) := by
  let Y := decode n (record i (draw n X))
  have ho : Ordered Y (start i) := decoded n i _
  have he : Match i Y X := decode_match i X
  have hb := (he.count le_rfl le_rfl).trans_le hc
  exact Window.initial ho hm (decode_strict reg i) (decode_window scan hj wide) hb small


theorem Window.block_cap (w : Window X l r J) (hc : 2*n*(r-l)+7*J ≤ c) :
    binCount X l r ≤ c := by
  have he := (abs_le.mp (w.basic le_rfl le_rfl w.wide)).2
  have hu : cdf r-cdf l ≤ 3*(r-l)/2 := by unfold cdf; nlinarith [w.right,w.lt]
  unfold Rate.mass at he
  apply Nat.cast_le (α:=ℝ) |>.mp
  nlinarith [mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α:=ℝ) n),
    sq_sqrt w.level,sq_sqrt (Nat.cast_nonneg (α:=ℝ) (binCount X l r)),w.level,
    sq_nonneg (4*√J-√(binCount X l r:ℝ))]

open MeasureTheory

theorem initial_event (n : ℕ) [NeZero n] :
    ∃ E : Set (Sample n), MeasurableSet E ∧ (iid n).real E ≤ 1/(n:ℝ)^4 ∧
      ∀ X ∉ E, ∀ j (i : Fin (j+1)) (m c : ℕ), 0 < m →
        1/(n:ℝ) ≤ stop i-start i → 2*n*(stop i-start i)+7*Rate.scanLevel n ≤ c →
        noise n c (Rate.scanLevel n) ≤ stop i-start i →
        let Y := decode n (record i (draw n X))
        let N := binCount Y (start i) (stop i)
        N ≤ c ∧ Initial (plan n N m c) Y (start i) (stop i)
          (2*noise n c (Rate.scanLevel n)) (bridgeBudget n c (2*m) (Rate.scanLevel n)
            (stop i-start i)) := by
  obtain ⟨E,hE,hp,he⟩ := Rate.reward_event n (NeZero.pos n)
  refine ⟨E,hE,hp,?_⟩
  intro X hx j i m c hm hw hc hs
  obtain ⟨reg,h⟩ := he X hx
  have hj := (Rate.scanLevel_pos (NeZero.pos n)).le
  have hb := (decode_window (h n).1 hj hw).block_cap hc
  have hb' := ((decode_match i X).count le_rfl le_rfl).symm.trans_le hb
  exact ⟨hb,decode_initial (h n).1 reg hj hm hw hb' hs⟩

end OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation.Width.Broad
