import RmgGap.Scans
import RmgGap.Shares
import HistogramAIC.LikelihoodGapSum

/-! # The gain and the gap of the best fit, bin by bin

On a good sample a long bin adds only a power of log n below one, apart from its bias. A short bin
adds at most the level of the scan. So the gain and the gap are governed by the number of short
bins. -/

open MeasureTheory Set Real Filter
open scoped Topology
noncomputable section
namespace OracleCount.RmgGap
open HistogramAIC.LikelihoodPilot HistogramAIC.LikelihoodPilot.Search
  HistogramAIC.LikelihoodPilot.Search.Mean HistogramAIC.LikelihoodPilot.Search.Mean.Grid
  HistogramAIC.LikelihoodPilot.Search.Mean.Segment
  HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Rate
  HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation
  HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation.Width
  HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation.Width.Broad
  HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation.Width.Broad.Growth
  HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation.Width.Short

/-- A bound for the symmetric deviance in terms of the deviance. -/
def double (a : ℝ) := 20*a*(1+log (100*a))

def swell (n : ℕ) := 2304*LongGrid.level n

/-- What a long bin adds at most. -/
def quiet (n : ℕ) := double (swell n) + swell n + tide n + 2

/-- What a short bin adds at most to the gap. -/
def loud (n : ℕ) := double (scanLevel n) + scanLevel n + 1

/-- The largest error of a count. -/
def drift (n : ℕ) (W : ℝ) := Broad.error (pathCap n W) (scanLevel n)

/-- What an exceptional bin adds at most. -/
def crude (n : ℕ) (W : ℝ) :=
  loud n + 4*drift n W*Strip.radius n W + 2*n*Strip.radius n W^3

/-- The error terms are at most one. -/
structure Tame (n : ℕ) (W : ℝ) : Prop where
  fine : LongGrid.Fine n
  round : 4*Strip.radius n W*(16*√(LongGrid.level n*(n*longWidth n))) +
    8*LongGrid.mesh n*drift n W ≤ 1
  thin : 4*drift n W*(4*longWidth n) + 2*n*(4*longWidth n)^3 ≤ 1

variable {n : ℕ} {W : ℝ} {X : Sample n} {l r : ℝ}

theorem double_nonneg {a : ℝ} (ha : 1 ≤ a) : 0 ≤ double a := by
  have := log_nonneg (show 1 ≤ 100*a by linarith)
  unfold double; positivity

theorem swell_one (t : Tame n W) : 1 ≤ swell n := by unfold swell; linarith [t.fine.one]

theorem err_le (K : ℕ) {J : ℝ} (hJ : 0 ≤ J) : Rate.err K J ≤ Broad.error K J := by
  unfold Rate.err Broad.error; linarith

variable [NeZero n]

omit [NeZero n] in
theorem Calm.window (g : Calm n X) (hs : Sizes n) : Window X 0 1 (scanLevel n) :=
  ⟨le_rfl, le_rfl, by rw [sub_zero]; exact div_le_self zero_le_one hs.sample.le,
    by linarith [hs.level.1], fun a b ha hb hw => g.scan n ha hb hw (Retain.full_cap X a b)⟩

theorem mass_half (e : Bin X l r) (hl : 0 ≤ l) (hr : r ≤ 1) :
    n*(r-l)/2 ≤ mass n l r ∧ mass n l r ≤ 2*n*(r-l) ∧ 1/2 ≤ mass n l r := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have h1 := (div_le_iff₀ hn).mp e.width
  have hw := e.lt
  rw [mass_eq]
  have a1 : 1/2 ≤ avg l r := by unfold avg; linarith
  have a2 : avg l r ≤ 2 := by unfold avg; linarith
  have h2 : 0 ≤ (n:ℝ)*(r-l) := mul_nonneg hn.le (by linarith)
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith

theorem gap_le {a : ℝ} (e : Bin X l r) (hl : 0 ≤ l) (hr : r ≤ 1) (ha : 1 ≤ a)
    (h : excess X l r ≤ a) : binGap X l r ≤ double a + wobble X l r := by
  rw [gap_eq e hl hr]
  have hk : 1 ≤ (binCount X l r:ℝ) := by exact_mod_cast (show 1 ≤ binCount X l r from e.count)
  have hy := (mass_half e hl hr).2.2
  have := (abs_le.mp (leading_scan hk hy ha h)).2
  have e1 : ((binCount X l r:ℝ) - mass n l r)*log (binCount X l r/mass n l r) =
      (mass n l r - binCount X l r)*log (mass n l r/binCount X l r) := by
    rw [← inv_div (mass n l r), log_inv]; ring
  rw [e1]; unfold double; linarith

omit [NeZero n] in
theorem cell_nn (hl : 0 ≤ l) (h : l ≤ r) : 0 ≤ (n:ℝ)*cell l r :=
  mul_nonneg (Nat.cast_nonneg _) (cell_nonneg hl h)

omit [NeZero n] in
/-- A bound for the wobble of any fitted bin of width at most d. -/
theorem wobble_crude (g : Calm n X) (hs : Sizes n) (e : Bin X l r) (hl : 0 ≤ l) (hr : r ≤ 1)
    (hc : cap X (pathCap n W) l r) {d : ℝ} (hd : r-l ≤ d) :
    wobble X l r ≤ 4*drift n W*d + 2*n*d^3 := by
  have hJ : 0 ≤ scanLevel n := by linarith [hs.level.1]
  have hD : 0 ≤ Rate.err (pathCap n W) (scanLevel n) := by unfold Rate.err; positivity
  have h1 := residual_upper hl hr e hD (Scan.prefix (g.scan _) g.regular hJ hl hr e hc)
  have h2 := gain_eq e hl hr
  have h3 := cell_upper hl e.lt.le hr
  have hw := e.lt
  have hn : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
  change cell l r ≤ _ at h3
  have h4 := pow_le_pow_left₀ (by linarith) hd 3
  have h5 := mul_le_mul_of_nonneg_left h3 hn
  have h6 := mul_le_mul_of_nonneg_left h4 hn
  have h7 : 4*Rate.err (pathCap n W) (scanLevel n)*(r-l) ≤ 4*drift n W*d := by
    have := err_le (pathCap n W) hJ
    unfold drift; gcongr; linarith
  have h8 : 0 ≤ (n:ℝ)*(r-l)^3/96 := by
    have := pow_nonneg (show 0 ≤ r-l by linarith) 3
    positivity
  linarith

/-- A long bin with a large deviance or wobble contains the right end of a grid interval that was
hit. -/
theorem long_hit (g : Good n W X) (t : Tame n W) (e : Bin X l r) (hl : 0 ≤ l) (hr : r ≤ 1)
    (hc : cap X (pathCap n W) l r) (long : 2*n*longWidth n ≤ mass n l r) :
    (swell n < excess X l r → ∃ z : LongGrid.Index n W, LongGrid.right z ∈ Ioc l r ∧
      X ∈ LongGrid.tests n W z) ∧
    (tide n + 1 < wobble X l r → ∃ z : LongGrid.Index n W, LongGrid.right z ∈ Ioc l r ∧
      X ∈ rough n W z) := by
  have hs := t.fine.base
  have w := g.window hs
  have hn := hs.pos
  have hm := LongGrid.positive hs
  have hJ : 0 ≤ scanLevel n := by linarith [hs.level.1]
  have hw : longWidth n ≤ r-l := by
    have := (mass_half e hl hr).2.1
    exact le_of_mul_le_mul_left (by linarith) hn
  have hrad : r-l ≤ Strip.radius n W := w.length hl hr e.lt.le hc
  obtain ⟨z, hx, hx', hy, hy', hxy⟩ := LongGrid.inward hs hl hr (by linarith [t.fine.room]) hrad
  have ha := hl.trans hx
  have hb := hy.trans hr
  have key : LongGrid.right z ∈ Ioc l r := ⟨hx.trans_lt hxy, hy⟩
  have e' : Bin X (LongGrid.left z) (LongGrid.right z) := Bisect.filled w hs.level.1 ha hb
    (by have hh : 4*LongGrid.mesh n ≤ LongGrid.right z - LongGrid.left z := by
          linarith [t.fine.room]
        linarith [t.fine.dense, mul_le_mul_of_nonneg_left hh hn.le])
  constructor
  · intro h
    refine ⟨z, key, ?_⟩
    unfold LongGrid.tests LongGrid.alarm
    rw [mem_ofPred_eq, linear_mass ha hxy.le hb]
    refine ⟨by linarith [(mass_half e' ha hb).2.2], e'.count, le_of_not_gt fun hlow => ?_⟩
    exact absurd (LongGrid.transfer t.fine w hl hr e long hx hx' hy hy' hxy hlow.le)
      (not_le.mpr h)
  · intro h
    refine ⟨z, key, hb, ?_⟩
    have big : n*longWidth n ≤ n*longWidth n := le_rfl
    have h1 := LongGrid.strip t.fine w hl (r := l+LongGrid.mesh n) (by linarith [t.fine.room])
      (by ring) le_rfl hx' hx big
    have h2 := LongGrid.strip t.fine w (l := r-LongGrid.mesh n) (by linarith [t.fine.room]) hr
      (by ring) (by linarith) le_rfl hy big
    have hD : 0 ≤ drift n W := by unfold drift Broad.error; positivity
    have hc' : binCount X (LongGrid.left z) (LongGrid.right z) ≤ pathCap n W := by
      have : binCount X l r ≤ pathCap n W := hc
      rw [count_add X hx (hxy.le.trans hy), count_add X hxy.le hy] at this
      omega
    have h3 := w.err ha hb hxy.le hc'
    rw [abs_sub_comm] at h3
    have h4 := fun u hu => (Scan.prefix (g.scan _) g.regular hJ hl hr e hc u hu).trans
      (err_le (pathCap n W) hJ)
    have h5 := wobble_round e e' hl hr hx hy hx' hy' hD h1 h2 h3 h4
    have h6 : 4*(r-l)*(16*√(LongGrid.level n*(n*longWidth n))) ≤
        4*Strip.radius n W*(16*√(LongGrid.level n*(n*longWidth n))) := by gcongr
    linarith [t.round]

/-- A bin with a large deviance that is not very short contains the right end of a hit. -/
theorem middle_hit (g : Good n W X) (t : Tame n W) (e : Bin X l r) (hl : 0 ≤ l) (hr : r ≤ 1)
    (big : size n 29 ≤ mass n l r) (h : Pair.center n < excess X l r) :
    ∃ z : Sharp.Index n 29, Sharp.right z ∈ Ioc l r ∧ X ∈ Sharp.tests n 0 29 z := by
  obtain ⟨z, hx, hy, e', he⟩ := Sharp.rounded t.fine.base (by norm_num) (g.window t.fine.base)
    hl hr e big
  have ha := hl.trans hx
  have hb := hy.trans hr
  refine ⟨z, ⟨hx.trans_lt e'.lt, hy⟩, ?_⟩
  unfold Sharp.tests LongGrid.alarm
  rw [mem_ofPred_eq, linear_mass ha e'.lt.le hb]
  refine ⟨by linarith [(mass_half e' ha hb).2.2], e'.count, ?_⟩
  change price n 0 - 1 ≤ excess X _ _
  unfold price
  norm_num
  linarith

/-- A very short bin between two observations with a very large deviance is a hit. -/
theorem short_hit (g : Good n W X) (t : Tame n W) {a b : Fin n} (e : Bin X (X a) (X b))
    (small : mass n (X a) (X b) < size n 29) (h : spike n < excess X (X a) (X b)) :
    X ∈ Insert.witness a b univ ⌊size n 31⌋₊ (size n 31) (spike n) := by
  have hs := t.fine.base
  have w := g.window hs
  have hl := (g.regular.inside a).1.le
  have hr := (g.regular.inside b).2.le
  have hL := hs.logLarge
  have h1 := (mass_half e hl hr).1
  have h2 := w.upper hl hr e.width
  have h3 := hs.level.2
  have h4 : 1 ≤ size n 29 := one_le_pow₀ (by linarith)
  have h5 : size n 31 = size n 29*(log n)^2 := by unfold size; ring
  have h6 : log n ≤ size n 29 := le_self_pow₀ (by linarith) (by norm_num)
  have h7 : 100*size n 29 ≤ size n 31 := by
    rw [h5, mul_comm]; exact mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)
  exact Insert.mem_witness g.regular (mem_univ _) e (by linarith)
    (Nat.le_floor (by linarith)) h.le

variable {k : ℕ}

theorem crude_ge (hs : Sizes n) (hr : 0 ≤ Strip.radius n W) : 0 ≤ loud n ∧ loud n ≤ crude n W := by
  have hJ := hs.level.1
  have hD : 0 ≤ drift n W := by
    have : 0 ≤ scanLevel n := by linarith
    unfold drift Broad.error; positivity
  have : 0 ≤ 4*drift n W*Strip.radius n W + 2*n*Strip.radius n W^3 := by positivity
  have := double_nonneg hJ
  unfold crude
  constructor
  · unfold loud; linarith
  · linarith

/-- A bound for the gain and the gap that needs no rare event. -/
theorem fit_crude (g : Calm n X) (hs : Sizes n) (hv : Valid (mle n k X) X)
    (hc : ∀ i, cap X (pathCap n W) (left (mle n k X) X i) (right (mle n k X) X i)) :
    train k X ≤ (k+1:ℕ)*crude n W ∧ gap k X ≤ (k+1:ℕ)*crude n W := by
  have w := g.window hs
  have hJ := hs.level.1
  have E := Trade.edges hv
  have e : ∀ i, Bin X (left (mle n k X) X i) (right (mle n k X) X i) :=
    fun i => ⟨(E i).width, (E i).occ⟩
  have dJ := double_nonneg hJ
  have key : ∀ i, Segment.gain X (left (mle n k X) X i) (right (mle n k X) X i) ≤ crude n W ∧
      binGap X (left (mle n k X) X i) (right (mle n k X) X i) ≤ crude n W := fun i => by
    have ex := g.scan _ (E i).lo (E i).hi (e i).width (hc i)
    have h1 := wobble_crude g hs (e i) (E i).lo (E i).hi (hc i)
      (w.length (E i).lo (E i).hi (e i).lt.le (hc i))
    have h2 := gap_le (e i) (E i).lo (E i).hi hJ ex
    have h3 := gain_eq (e i) (E i).lo (E i).hi
    have h4 := cell_nn (n := n) (E i).lo (e i).lt.le
    change _ ≤ 4*drift n W*Strip.radius n W + 2*n*Strip.radius n W^3 at h1
    unfold crude loud
    constructor <;> linarith
  constructor
  · rw [train_sum hv]
    simpa using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => (key i).1
  · rw [gap_sum hv]
    simpa using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => (key i).2

/-- The number of bins that are not long. -/
def shorts (n : ℕ) (L R : Fin (k+1) → ℝ) : Finset (Fin (k+1)) :=
  Finset.univ.filter fun i => mass n (L i) (R i) < 2*n*longWidth n

/-- The gain and the gap in terms of the number of short bins. -/
theorem fit_bounds (g : Good n W X) (t : Tame n W) (hv : Valid (mle n k X) X)
    (hc : ∀ i, cap X (pathCap n W) (left (mle n k X) X i) (right (mle n k X) X i)) :
    let L := left (mle n k X) X
    let R := right (mle n k X) X
    train k X ≤ ((shorts n L R).card:ℝ)*spike n + (k+1:ℕ)*quiet n + (4*few n+2)*crude n W -
        n*∑ i, cell (L i) (R i) ∧
    gap k X ≤ ((shorts n L R).card:ℝ)*loud n + (k+1:ℕ)*quiet n + (4*few n+2)*crude n W := by
  classical
  intro L R
  have hs := t.fine.base
  have w := g.window hs
  have hL := hs.logLarge
  have hn := hs.pos
  have hJ := hs.level.1
  have E := Trade.edges hv
  have e : ∀ i, Bin X (L i) (R i) := fun i => ⟨(E i).width, (E i).occ⟩
  have lo : ∀ i, 0 ≤ L i := fun i => (E i).lo
  have hi : ∀ i, R i ≤ 1 := fun i => (E i).hi
  let B₁ := Finset.univ.filter fun i => 2*n*longWidth n ≤ mass n (L i) (R i) ∧
    swell n < excess X (L i) (R i)
  let B₂ := Finset.univ.filter fun i => 2*n*longWidth n ≤ mass n (L i) (R i) ∧
    tide n + 1 < wobble X (L i) (R i)
  let B₃ := Finset.univ.filter fun i => size n 29 ≤ mass n (L i) (R i) ∧
    Pair.center n < excess X (L i) (R i)
  let B₄ := Finset.univ.filter fun i => (i ≠ 0 ∧ i ≠ Fin.last k) ∧ mass n (L i) (R i) < size n 29 ∧
    spike n < excess X (L i) (R i)
  have c₁ : (B₁.card:ℝ) ≤ few n := (card_hits hv (LongGrid.tests n W) LongGrid.right B₁
    fun i hi' => by
      have := (Finset.mem_filter.mp hi').2
      exact (long_hit g t (e i) (lo i) (hi i) (hc i) this.1).1 this.2).trans g.long
  have c₂ : (B₂.card:ℝ) ≤ few n := (card_hits hv (rough n W) LongGrid.right B₂
    fun i hi' => by
      have := (Finset.mem_filter.mp hi').2
      exact (long_hit g t (e i) (lo i) (hi i) (hc i) this.1).2 this.2).trans g.rough
  have c₃ : (B₃.card:ℝ) ≤ few n := (card_hits hv (Sharp.tests n 0 29) Sharp.right B₃
    fun i hi' => by
      have := (Finset.mem_filter.mp hi').2
      exact middle_hit g t (e i) (lo i) (hi i) this.1 this.2).trans g.middle
  have c₄ : (B₄.card:ℝ) ≤ few n := (card_hits hv
    (fun p : Fin n × Fin n => Insert.witness p.1 p.2 univ ⌊size n 31⌋₊ (size n 31) (spike n))
    (fun p => X p.2) B₄ fun i hi' => by
      obtain ⟨⟨h0, h1⟩, h2, h3⟩ := (Finset.mem_filter.mp hi').2
      obtain ⟨a, ha⟩ : ∃ a, X a = L i := by
        obtain ⟨i', rfl⟩ := Fin.exists_succ_eq.mpr h0
        exact ⟨mle n k X i', by simp [L, left]⟩
      obtain ⟨b, hb⟩ : ∃ b, X b = R i := by
        obtain ⟨i', rfl⟩ := Fin.exists_castSucc_eq.mpr h1
        exact ⟨mle n k X i', by simp [R, right]⟩
      have hh := e i
      rw [← ha, ← hb] at hh h2 h3
      refine ⟨(a, b), ?_, short_hit g t hh h2 h3⟩
      change X b ∈ Ioc (L i) (R i)
      rw [hb]; exact ⟨(e i).lt, le_rfl⟩).trans g.short
  let B := B₁ ∪ (B₂ ∪ (B₃ ∪ (B₄ ∪ {0, Fin.last k})))
  have cB : (B.card:ℝ) ≤ 4*few n + 2 := by
    have h0 : ({0, Fin.last k} : Finset (Fin (k+1))).card ≤ 2 := Finset.card_le_two
    have : B.card ≤ B₁.card + (B₂.card + (B₃.card + (B₄.card + 2))) :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_left ((Finset.card_union_le _ _).trans
        (Nat.add_le_add_left ((Finset.card_union_le _ _).trans (Nat.add_le_add_left
          ((Finset.card_union_le _ _).trans (Nat.add_le_add_left h0 _)) _)) _)) _)
    have : (B.card:ℝ) ≤ B₁.card + (B₂.card + (B₃.card + (B₄.card + 2))) := by exact_mod_cast this
    linarith
  have sw := swell_one t
  have dS := double_nonneg sw
  have dJ := double_nonneg hJ
  have td : 0 ≤ tide n := rpow_nonneg (by linarith) _
  have q0 : 2 ≤ quiet n := by unfold quiet; linarith
  have sp0 : 0 ≤ spike n := by
    have := log_nonneg (show 1 ≤ log n by linarith)
    unfold spike Pair.center; positivity
  have l0 : 0 ≤ loud n := by unfold loud; linarith
  have hD : 0 ≤ drift n W := by
    have : 0 ≤ scanLevel n := by linarith
    unfold drift Broad.error; positivity
  have rad : ∀ i, R i - L i ≤ Strip.radius n W := fun i =>
    w.length (lo i) (hi i) (e i).lt.le (hc i)
  have rad0 : 0 ≤ Strip.radius n W := (sub_nonneg.mpr (e 0).lt.le).trans (rad 0)
  have cr0 : loud n ≤ crude n W := by 
    have : 0 ≤ 4*drift n W*Strip.radius n W + 2*n*Strip.radius n W^3 := by positivity
    unfold crude; linarith
  -- each bin
  have key : ∀ i, (excess X (L i) (R i) + wobble X (L i) (R i) ≤
      (if i ∈ shorts n L R then spike n else 0) + quiet n + (if i ∈ B then crude n W else 0)) ∧
      binGap X (L i) (R i) ≤
      (if i ∈ shorts n L R then loud n else 0) + quiet n + (if i ∈ B then crude n W else 0) := by
    intro i
    have ex : excess X (L i) (R i) ≤ scanLevel n :=
      g.scan _ (lo i) (hi i) (e i).width (hc i)
    by_cases hB : i ∈ B
    · have h1 := wobble_crude g.toCalm hs (e i) (lo i) (hi i) (hc i) (rad i)
      have h2 := gap_le (e i) (lo i) (hi i) hJ ex
      have h3 : excess X (L i) (R i) + wobble X (L i) (R i) ≤ crude n W := by
        unfold crude loud; linarith
      have h4 : binGap X (L i) (R i) ≤ crude n W := by unfold crude loud; linarith
      rw [ite_eq_left hB]
      constructor <;> split_ifs <;> linarith
    rw [ite_eq_right hB]
    simp only [B, Finset.mem_union, not_or, Finset.mem_insert, Finset.mem_singleton] at hB
    obtain ⟨b₁, b₂, b₃, b₄, b₅⟩ := hB
    simp only [B₁, B₂, B₃, B₄, Finset.mem_filter, Finset.mem_univ, true_and, not_and,
      not_lt] at b₁ b₂ b₃ b₄
    by_cases hS : i ∈ shorts n L R
    · rw [ite_eq_left hS, ite_eq_left hS]
      have hm : mass n (L i) (R i) < 2*n*longWidth n := (Finset.mem_filter.mp hS).2
      have hw : R i - L i ≤ 4*longWidth n := by
        have := (mass_half (e i) (lo i) (hi i)).1
        exact le_of_mul_le_mul_left (by linarith) hn
      have h1 := (wobble_crude g.toCalm hs (e i) (lo i) (hi i) (hc i) hw).trans t.thin
      have h2 := gap_le (e i) (lo i) (hi i) hJ ex
      have h3 : excess X (L i) (R i) ≤ spike n := by
        rcases le_or_gt (size n 29) (mass n (L i) (R i)) with h | h
        · have := log_nonneg (show 1 ≤ log n by linarith)
          have := b₃ h
          unfold spike; linarith
        · exact b₄ ⟨b₅.1, b₅.2⟩ h
      constructor
      · linarith
      · unfold loud; linarith
    · rw [ite_eq_right hS, ite_eq_right hS]
      have hm : 2*n*longWidth n ≤ mass n (L i) (R i) := by
        by_contra h
        exact hS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_le.mp h⟩)
      have h1 := b₁ hm
      have h2 := b₂ hm
      have h3 := gap_le (e i) (lo i) (hi i) sw h1
      unfold quiet
      constructor <;> linarith
  have total : ∀ a : ℝ, ∑ i, ((if i ∈ shorts n L R then a else 0) + quiet n +
      (if i ∈ B then crude n W else 0)) =
      ((shorts n L R).card:ℝ)*a + (k+1:ℕ)*quiet n + B.card*crude n W := fun a => by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    simp
  have last := mul_le_mul_of_nonneg_right cB (l0.trans cr0)
  constructor
  · rw [train_sum hv]
    have : ∑ i, Segment.gain X (L i) (R i) = ∑ i, (excess X (L i) (R i) + wobble X (L i) (R i)) -
        n*∑ i, cell (L i) (R i) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => gain_eq (e i) (lo i) (hi i)
    change ∑ i, Segment.gain X (L i) (R i) ≤ _
    rw [this]
    have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => (key i).1
    rw [total] at this
    linarith
  · rw [gap_sum hv]
    have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => (key i).2
    rw [total] at this
    exact this.trans (by linarith)

end OracleCount.RmgGap
