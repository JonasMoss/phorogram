module
public import HistogramAIC.LikelihoodPulseSlope
import Mathlib.Tactic

/-! Transferring activation certificates and derivatives to decoded blocks.
See oracle/notes/likelihood-count.md, "Concentration on the price mesh in Lean". -/
open Set Real Filter
open scoped Topology NNReal
noncomputable section
@[expose] public section
namespace OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation.Width.Short

open Rate PoissonGrid Broad

namespace LocalData

variable {n j : ℕ} {X Y : Sample n} {i : Fin (j+1)} {l r L R : ℝ}

abbrev sample (i : Fin (j+1)) (X : Sample n) := decode n (record i (draw n X))

theorem strict (i : Fin (j+1)) (X : Sample n) (k : Fin n) : start i < sample i X k := by
  rw [sample,decode_record,Function.comp_apply,pad]
  split
  · rename_i h
    exact h.1
  linarith [(equal_blocks j).1.hi i,(equal_blocks j).2 i]

theorem observed (h : Match i X Y) (hl : start i ≤ l) (hr : r ≤ stop i) (F : ℝ → ℝ) :
    (∑ k, if X k ∈ Ioc l r then F (X k) else 0) =
      ∑ k, if Y k ∈ Ioc l r then F (Y k) else 0 := by
  obtain ⟨σ,hσ⟩ := h
  rw [← Equiv.sum_comp σ (fun k => if Y k ∈ Ioc l r then F (Y k) else 0)]
  apply Finset.sum_congr rfl
  intro k _
  have he := hσ k
  simp only [mem_Ioc] at *
  split_ifs <;> grind

theorem gap_eq (h : Match i X Y) (hl : start i ≤ l) (hr : r ≤ stop i) :
    binGap X l r = binGap Y l r := by
  have hh : Trade.ht X l r = Trade.ht Y l r := by unfold Trade.ht; rw [h.count hl hr]
  simp only [binGap,hh]
  rw [observed h hl hr (fun x => log (Trade.ht Y l r / density x))]

theorem deriv (h : Match i X Y) (hl : start i ≤ l) (hr : r ≤ stop i) (φ v : Map) (t : ℝ) :
    slope X φ v l r t = slope Y φ v l r t := by
  unfold slope
  rw [h.count hl hr,observed h hl hr (fun x => v t x / density (φ t x))]

theorem bin (h : Match i X Y) (hl : start i ≤ l) (hr : r ≤ stop i)
    (e : Bin X l r) : Bin Y l r := by
  obtain ⟨σ,hσ⟩ := h
  obtain ⟨k,hk⟩ := e.occ
  exact ⟨e.width,σ k,(hσ k (.inl ⟨hl.trans_lt hk.1,hk.2.trans hr⟩)) ▸ hk⟩

theorem cut (h : Match i X Y) (hl : start i ≤ l) (hr : l ≤ stop i)
    (a : allowed X (start i) (stop i) l) : allowed Y (start i) (stop i) l := by
  rcases hl.eq_or_lt with he|he
  · exact .inl he.symm
  rcases a with a|a|⟨k,rfl⟩
  · exact .inl a
  · exact .inr (.inl a)
  obtain ⟨σ,hσ⟩ := h
  exact .inr (.inr ⟨σ k,(hσ k (.inl ⟨he,hr⟩)).symm⟩)


variable {g : Rule} {z : Fin n × Fin n}

theorem pair (h : Match i X Y) (hl : start i ≤ L) (hr : R ≤ stop i)
    (a : g.eligible X L R z) {u : Fin n × Fin n} (ha : Y u.1 = X z.1) (hb : Y u.2 = X z.2) :
    g.eligible Y L R u ∧ Rule.score Y u = Rule.score X z := by
  have hc := h.count (hl.trans a.1.le) (a.2.1.le.trans hr)
  simpa only [Rule.eligible,Rule.score,excess,ha,hb,← hc,and_true] using a

theorem initial (hl : start i ≤ L) (hr : R ≤ stop i) (a : g.Initial X L R z) :
    ∃ u : Fin n × Fin n, sample i X u.1 = X z.1 ∧ sample i X u.2 = X z.2 ∧
      g.Initial (sample i X) L R u := by
  let Y := sample i X
  have h : Match i Y X := decode_match i X
  obtain ⟨σ,hσ⟩ := h
  have match' : Match i Y X := ⟨σ,hσ⟩
  have back (k : Fin n) (hk : X k ∈ Ioo L R) : Y (σ.symm k) = X k := by
    have ht := hσ (σ.symm k)
    rw [σ.apply_symm_apply] at ht
    exact ht (.inr ⟨hl.trans_lt hk.1,hk.2.le.trans hr⟩)
  have fwd (k : Fin n) (hk : Y k ≤ R) : X (σ k) = Y k :=
    (hσ k (.inl ⟨strict i X k,hk.trans hr⟩)).symm
  have e := a.pair
  let u := (σ.symm z.1,σ.symm z.2)
  have ha : Y u.1 = X z.1 := back _ ⟨e.1,e.2.2.1.trans e.2.1⟩
  have hb : Y u.2 = X z.2 := back _ ⟨e.1.trans e.2.2.1,e.2.1⟩
  obtain ⟨eu,su⟩ := pair match'.symm hl hr e (u:=u) ha hb
  unfold Y at ha hb
  refine ⟨u,ha,hb,(match'.count hl hr).trans_le a.count,eu,?_,?_,a.high.trans_eq su.symm,
    ?_,?_,?_,?_⟩
  · intro v ne hv
    obtain ⟨ev,sv⟩ := pair match' hl hr hv (u:=(σ v.1,σ v.2))
      (fwd _ (hv.2.2.1.trans hv.2.1).le) (fwd _ hv.2.1.le)
    have neq : (σ v.1,σ v.2) ≠ z := by
      intro eq
      apply ne
      exact Prod.ext (σ.eq_symm_apply.mpr (congrArg Prod.fst eq))
        (σ.eq_symm_apply.mpr (congrArg Prod.snd eq))
    simpa only [sv,← su] using a.gap _ neq ev
  · intro k hk
    have he := fwd k hk.2
    simpa only [he] using a.edges (σ k) (he.symm ▸ hk)
  · simpa only [ha] using a.left
  · simpa only [hb] using a.right
  · simpa only [ha,hb] using a.short
  intro j k h₁ h₂ h₃
  have h4 := fwd j (h₂.trans h₃).le
  have h5 := fwd k h₃.le
  simpa only [h4,h5] using a.widths (σ j) (σ k) (by rw [h4]; exact h₁)
    (by rw [h4,h5]; exact h₂) (by rw [h5]; exact h₃)

theorem active {E D C P : ℕ} {h : Scale n E} {a : Activation.Block n}
    (hl : start a ≤ l) (hr : r ≤ stop a) (act : Activation.active h D C P X a l r) :
    Activation.active h D C P (sample a X) a l r := by
  obtain ⟨tiny,high,j,k,b,ej,ek,hz⟩ := act
  obtain ⟨ha,hb⟩ := (layout (E:=E) a).inside b
  obtain ⟨u,hu,hv,hinit⟩ := initial ha hb hz
  refine ⟨tiny,?_,u.1,u.2,b,hu.trans ej,hv.trans ek,hinit⟩
  unfold excess
  rw [(decode_match a X).count hl hr]
  exact high


variable [NeZero n] {E D C P : ℕ} {h : Scale n E} {a : Activation.Block n}
  {W U V G ε s t : ℝ} {φ v : Map}

def flow (h : Scale n E) (D C P : ℕ) (a : Activation.Block n) (X : Sample n) :=
  (rule h D P (price n C)).path (sample a X) (lower E a) (upper E a) (start a) (stop a)

def velocity (h : Scale n E) (D C P : ℕ) (a : Activation.Block n) (X : Sample n) :=
  (rule h D P (price n C)).field (sample a X) (start a) (stop a) (lower E a) (upper E a)
    (flow h D C P a X)

def Wide (Y : Sample n) (a : Activation.Block n) (W : ℝ) (D : ℕ) (V ε : ℝ) (φ v : Map) :=
  ∀ l r, start a ≤ l → r ≤ stop a → Bin Y l r → binCount Y l r ≤ pathCap n W →
    allowed Y (start a) (stop a) l → allowed Y (start a) (stop a) r →
    ∀ s ∈ Icc (-(duration n)) (duration n),
      |slope Y φ v l r s| ≤ V ∧
      (2*n*longWidth n ≤ Rate.mass n l r → |slope Y φ v l r s - binGap Y l r| ≤ ε) ∧
      (Rate.mass n l r ≤ size n D → |slope Y φ v l r s| ≤ ε)

theorem combine (wide : Wide (sample a X) a W D V ε φ v)
    (pulse : Pulse.Bounds h D C P W U ε (sample a X) a)
    (he : 0 ≤ ε) (hl : start a ≤ l) (hr : r ≤ stop a) (e : Bin X l r)
    (cap : binCount X l r ≤ pathCap n W) (left : allowed X (start a) (stop a) l)
    (right : allowed X (start a) (stop a) r) (bound : |binGap X l r| ≤ G)
    (hs : s ∈ Icc (-(duration n)) (duration n)) (ht : t ∈ Icc (-(duration n)) (duration n)) :
    |slope X φ v l r s + slope X (flow h D C P a X) (velocity h D C P a X) l r t -
      binGap X l r| ≤ 2*ε + (V+U+G)*Activation.miss h D C P X a l r := by
  have hm : Match a X (sample a X) := (decode_match a X).symm
  have b := bin hm hl hr e
  have c := (hm.count hl hr).symm.trans_le cap
  obtain ⟨wb,wl,wt⟩ := wide l r hl hr b c (cut hm hl (e.lt.le.trans hr) left)
    (cut hm (hl.trans e.lt.le) hr right) s hs
  obtain ⟨pb,pl,pt⟩ := pulse l r hl hr b c t ht
  rw [deriv hm hl hr,deriv hm hl hr (flow h D C P a X),gap_eq hm hl hr]
  rw [gap_eq hm hl hr] at bound
  unfold flow velocity
  by_cases long : 2*n*longWidth n ≤ Rate.mass n l r
  · rw [Activation.miss,ite_eq_right (fun hh => long.not_gt hh.1),mul_zero,add_zero]
    rw [add_sub_right_comm]
    exact (abs_add_le _ _).trans ((add_le_add (wl long) (pl long)).trans_eq (by ring))
  by_cases ok : Activation.active h D C P X a l r
  · rw [Activation.miss,ite_eq_right (fun hh => hh.2 ok),mul_zero,add_zero,add_sub_assoc]
    exact (abs_add_le _ _).trans ((add_le_add (wt ok.1) (pt (active hl hr ok))).trans_eq (by ring))
  rw [Activation.miss,ite_eq_left ⟨lt_of_not_ge long,ok⟩,mul_one]
  exact (abs_sub _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add wb pb)) bound).trans
    (le_add_of_nonneg_left (by positivity)))


variable {k : ℕ} {z : ℝ} {bins : List Slack.Edge}

theorem path (wide : Wide (sample a X) a W D V ε φ v)
    (pulse : Pulse.Bounds h D C P W U ε (sample a X) a)
    (he : 0 ≤ ε) (ready : Pair.Ready X W)
    (hg : gapBound n (pathCap n W) (scanLevel n) ≤ G)
    (chain : Chain X (pathCap n W) l r k z bins)
    (hl : start a ≤ l) (hr : r ≤ stop a)
    (left : allowed X (start a) (stop a) l) (right : allowed X (start a) (stop a) r)
    (hs : s ∈ Icc (-(duration n)) (duration n)) (ht : t ∈ Icc (-(duration n)) (duration n)) :
    |sumOn bins (slope X φ v) s +
      sumOn bins (slope X (flow h D C P a X) (velocity h D C P a X)) t -
      tally bins (binGap X)| ≤ 2*ε*k + (V+U+G)*tally bins (Activation.miss h D C P X a) := by
  have g := (equal_blocks (Pair.joins n)).1
  have bnd {x y : ℝ} (hx : start a ≤ x) (hy : y ≤ stop a) (e : Bin X x y)
      (c : cap X (pathCap n W) x y) : |binGap X x y| ≤ G :=
    (scan_gap (ready.2.scan _) ready.2.regular h.base.level.1
      ((g.lo a).trans hx) (hy.trans (g.hi a)) e c).trans hg
  induction chain with
  | single e c =>
    simpa [sumOn,tally] using combine wide pulse he hl hr e c left right (bnd hl hr e c) hs ht
  | cons e c o tail ih =>
    have mid : allowed X (start a) (stop a) _ := .inr (.inr o)
    have hy := tail.lt.le.trans hr
    have h₁ := combine wide pulse he hl hy e c left mid (bnd hl hy e c) hs ht
    have h₂ := ih (hl.trans e.lt.le) hr mid right
    simp only [sumOn,tally,List.map_cons,List.sum_cons] at h₂ ⊢
    push_cast
    apply abs_le.mpr
    constructor <;> linarith [(abs_le.mp h₁).1,(abs_le.mp h₁).2,
      (abs_le.mp h₂).1,(abs_le.mp h₂).2]

theorem total {q : Activation.Block n → ℕ} {cuts : Activation.Block n → List Slack.Edge}
    {Φ ν : Activation.Block n → Map}
    (wide : ∀ i, Wide (sample i X) i W D V ε (Φ i) (ν i))
    (pulse : ∀ i, Pulse.Bounds h D C P W U ε (sample i X) i)
    (he : 0 ≤ ε) (ready : Pair.Ready X W)
    (hg : gapBound n (pathCap n W) (scanLevel n) ≤ G)
    (paths : ∀ i, Chain X (pathCap n W) (start i) (stop i) (q i)
      (tally (cuts i) (gain X)) (cuts i))
    (hs : s ∈ Icc (-(duration n)) (duration n)) (ht : t ∈ Icc (-(duration n)) (duration n)) :
    |(∑ i, (sumOn (cuts i) (slope X (Φ i) (ν i)) s +
      sumOn (cuts i) (slope X (flow h D C P i X) (velocity h D C P i X)) t)) -
      ∑ i, tally (cuts i) (binGap X)| ≤ 2*ε*(↑(∑ i, q i : ℕ)) +
        (V+U+G)*(∑ i, tally (cuts i) (Activation.miss h D C P X i)) := by
  rw [← Finset.sum_sub_distrib,Nat.cast_sum,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun i _ =>
    path (wide i) (pulse i) he ready hg (paths i) le_rfl le_rfl (.inl rfl)
      (.inr (.inl rfl)) hs ht))


omit [NeZero n] in
theorem gap_rate (hw : 1 ≤ W) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ n : ℕ in atTop,
      gapBound n (pathCap n W) (scanLevel n) ≤ A*log n*log (log n) := by
  have hp : 0 < W := by linarith
  refine ⟨100000*W^3 + 300000,by positivity,?_⟩
  filter_upwards [Pair.geometry hw,Witness.scheduled] with n g hs
  have hl : 508 ≤ log n := by linarith [hs.base.logLarge]
  have hj := hs.base.level
  have hj' : 0 < scanLevel n := by linarith [hj.1]
  have hn := hs.base.pos
  have hlog : 0 < log n := by linarith
  have h1 : 1+log (100*scanLevel n) ≤ 1201*log (log n) := by
    have h := log_le_log (by positivity : 0 < 100*scanLevel n)
      (by linarith [hj.2] : 100*scanLevel n ≤ 1200*log n)
    rw [log_mul (by norm_num) hlog.ne'] at h
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 1200),hs.loglog]
  have h2 : scanLevel n * (1+log (100*scanLevel n)) ≤
      12*log n*(1201*log (log n)) :=
    (mul_le_mul_of_nonneg_left h1 hj'.le).trans
      (mul_le_mul_of_nonneg_right hj.2 (by linarith [hs.loglog]))
  let K := pathCap n W
  have hc : Pair.cost n K ≤ 100000*W^3*log n := by
    have h := (g.bin_costs hl le_rfl g.pos.le).1
    have hu := Pair.cell_cube g.sample W
    unfold Pair.center at hu
    unfold K pathCap
    linarith [show 0 ≤ W^3*log n by positivity]
  have he : 0 ≤ Rate.err K (scanLevel n) := by unfold Rate.err; positivity
  have hf : 0 ≤ spanBound n K (scanLevel n) := by unfold spanBound; positivity
  have hd := mul_le_mul_of_nonneg_left (by linarith [hs.loglog] : 1 ≤ log (log n))
    (show 0 ≤ W^3*log n by positivity)
  unfold Pair.cost rewardBound at hc
  change gapBound n K _ ≤ _
  unfold gapBound
  linarith [mul_nonneg he hf,show 0 ≤ (n:ℝ)*spanBound n K (scanLevel n)^3 by positivity,
    mul_pos hlog (by linarith [hs.loglog] : 0 < log (log n))]

omit [NeZero n] in
theorem negligible (A : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, A*log (log n)*scale n ≤ δ*root n := by
  have ht : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h := ((isLittleO_log_rpow_atTop (show (0:ℝ) < 1/3 by norm_num)).tendsto_div_nhds_zero.comp
    ht).const_mul A
  rw [mul_zero] at h
  filter_upwards [Growth.pos,h.eventually (ge_mem_nhds
    (by positivity : 0 < δ*(2/3:ℝ)^(1/3:ℝ)))] with n hn hu
  obtain ⟨hn,hl⟩ := hn
  change A*(log (log n)/(log n)^(1/3:ℝ)) ≤ _ at hu
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)] at hu
  unfold scale factor
  rw [mul_rpow (by norm_num : (0:ℝ) ≤ 2/3) hl.le,← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_right hu (show 0 ≤ root n by unfold root; positivity)]


open MeasureTheory

def broad (hs : Sizes n) (a : Activation.Block n) (X : Sample n) :=
  Broad.choose (groupSize n) (cutoff n) ((equal_blocks _).2 a).le hs.floor_pos (sample a X)

def Combined (h : Scale n E) (D C P : ℕ) (X : Sample n)
    (cuts : Activation.Block n → List Slack.Edge) (s t : ℝ) :=
  ∑ i, (sumOn (cuts i) (slope X ((broad h.base i X).motion (sample i X))
    (speedAt (broad h.base i X) (sample i X))) s +
    sumOn (cuts i) (slope X (flow h D C P i X) (velocity h D C P i X)) t)

variable {M γ : ℝ}

omit [NeZero n] in
theorem uniform (hV : 1 ≤ V) (hW : 20000*V ≤ W) (hM : 0 < M) (hγ : 0 < γ)
    (hC : 221200 ≤ C) (hD : C + 29 ≤ D) (hE : C + 5*D + 21 ≤ E)
    (hP : C + 2*E + 8*D + 25 ≤ P) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ h : Scale n E, ∀ [NeZero n],
      ∃ F : Set (Sample n), MeasurableSet F ∧ (iid n).real F ≤ 693770/(log n)^4 ∧
      ∀ X ∉ F, Pair.Ready X W → ∀ p ∈ MergePrice.mesh n V W M γ,
        ∀ (q : Activation.Block n → ℕ) (cuts : Activation.Block n → List Slack.Edge) (η : ℝ),
        (∀ i, Chain X (pathCap n W) (start i) (stop i) (q i)
          (tally (cuts i) (gain X)) (cuts i)) →
        Activation.Selected X W p η q cuts → η ≤ scale n/log n →
        ∀ s ∈ Icc (-(duration n)) (duration n), ∀ t ∈ Icc (-(duration n)) (duration n),
          |Combined h D C P X cuts s t - ∑ i, tally (cuts i) (binGap X)| ≤
            2*ε*(↑(∑ i, q i : ℕ)) + ε*root n := by
  have hw : 1 ≤ W := by linarith
  obtain ⟨m,_,ha⟩ := Activation.uniform hV hW hM hγ hC hD hE hP
  obtain ⟨A,hA,hp⟩ := Pulse.uniform hw D E P
  obtain ⟨B,hB,hb⟩ := Broad.speed_event hw
  obtain ⟨G,hG,hg⟩ := gap_rate hw
  filter_upwards [ha,hp ε he,hb,hg,Broad.long_uniform hw he,Broad.polylog_uniform D he,
    Activation.rate m,negligible ((B+A+G)*(50+40*m)) he,Witness.scheduled]
    with n act pulse speed gap long tiny rate small hs
  obtain ⟨h,F,hF,pF,aF⟩ := act
  obtain ⟨sz,sp⟩ := speed
  obtain ⟨sz',lo⟩ := long
  refine ⟨h,?_⟩
  intro inst
  obtain ⟨I,hI,pI,aI⟩ := sp
  obtain ⟨J,hJ,pJ,aJ⟩ := lo
  have hn := h.base.pos
  have hl := log_pos h.base.sample
  have hll : 0 < log (log n) := by linarith [hs.loglog]
  refine ⟨F ∪ I ∪ J,(hF.union hI).union hJ,?_,?_⟩
  · have hu : 2/(n:ℝ)^4 ≤ 2/(log n)^4 := by
      gcongr
      linarith [log_le_sub_one_of_pos hn]
    apply (measureReal_union_le _ _).trans
    exact (add_le_add ((measureReal_union_le _ _).trans (add_le_add pF (pI.trans hu)))
      (pJ.trans hu)).trans_eq (by ring)
  intro X hx ready p price q cuts η paths sel net s ht t hu
  obtain ⟨_,scan,ok,bs⟩ := aI X (fun e => hx (.inl (.inr e)))
  have bl := (aJ X (fun e => hx (.inr e))).2.2.2
  have bt := tiny sz X scan ok
  have wb (i : Activation.Block n) : Wide (sample i X) i W D (B*log n) ε
      ((broad h.base i X).motion (sample i X)) (speedAt (broad h.base i X) (sample i X)) := by
    intro l r left right bin cap a b u hTime
    refine ⟨(bs i).1 l r left right bin cap a b u hTime,
      fun high => bl i l r left right bin cap high a b u hTime,?_⟩
    intro low
    exact bt i l r left right bin (by simpa only [rpow_natCast,size] using low) a b u hTime
  have pb (i : Activation.Block n) := pulse h C (sample i X) i
    (decode_window scan (by linarith [h.base.level.1])
      (by rw [Pair.block_width]; exact h.base.wide))
  have paid := (aF X (fun e => hx (.inl (.inl e))) ready p price q cuts η paths sel).trans
    (rate η net)
  apply (total wb pb he.le ready gap paths ht hu).trans
  apply add_le_add_right
  apply (mul_le_mul_of_nonneg_left paid (by positivity)).trans
  have hd : 0 < scale n := by unfold scale root factor; positivity
  calc
    _ ≤ (B*log n*log (log n)+A*log n*log (log n)+G*log n*log (log n)) *
        ((50+40*m)*(scale n/log n)) := by
      have hh := le_mul_of_one_le_right (show 0 ≤ B*log n by positivity)
        (by linarith [hs.loglog] : 1 ≤ log (log n))
      gcongr
    _ = ((B+A+G)*(50+40*m))*log (log n)*scale n := by field_simp
    _ ≤ _ := small


omit [NeZero n] in
theorem fitted (hV : 1 ≤ V) (hW : 20000*V ≤ W) (hM : 0 < M) (hγ : 0 < γ)
    (hC : 221200 ≤ C) (hD : C + 29 ≤ D) (hE : C + 5*D + 21 ≤ E)
    (hP : C + 2*E + 8*D + 25 ≤ P) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ h : Scale n E, ∀ [NeZero n],
      ∃ F : Set (Sample n), MeasurableSet F ∧ (iid n).real F ≤ 693770/(log n)^4 ∧
      ∀ X ∉ F, Pair.Ready X W → ∀ (k : ℕ) (q : Activation.Block n → ℕ)
        (cuts : Activation.Block n → List Slack.Edge) (η : ℝ),
        Valid (mle n k X) X → (↑(k+1:ℕ):ℝ) ≤ M*scale n →
        (∀ i, Chain X (pathCap n W) (start i) (stop i) (q i)
          (tally (cuts i) (gain X)) (cuts i)) →
        (∑ i, q i) + Pair.joins n = k+1 →
        (∑ i, Retain.damage k X (cuts i)) ≤ 12*Pair.joins n →
        |gap k X - ∑ i, tally (cuts i) (binGap X)| ≤
          9*Pair.joins n*gapBound n (pathCap n W) (scanLevel n) →
        (∃ p ∈ MergePrice.mesh n V W M γ, Activation.Near X W p η q cuts) →
        η ≤ scale n/log n →
        ∀ s ∈ Icc (-(duration n)) (duration n), ∀ t ∈ Icc (-(duration n)) (duration n),
          |Combined h D C P X cuts s t - gap k X| ≤ ε*root n := by
  have he' := half_pos he
  filter_upwards [uniform hV hW hM hγ hC hD hE hP he',
    split_small (by linarith : 1 ≤ W) he',Mean.scales.2.1.eventually_ge_atTop (2*M+1),
    Growth.pos] with n hu hs hf hn
  obtain ⟨h,hu⟩ := hu
  refine ⟨h,?_⟩
  intro inst
  obtain ⟨F,hF,hp,ha⟩ := hu
  refine ⟨F,hF,hp,?_⟩
  rintro X hx ready k q cuts η valid upper paths count damage split ⟨p,mem,near⟩ small s h₁ t h₂
  have bd := ha X hx ready p mem q cuts η paths (.inl ⟨k,valid,damage,near⟩) small s h₁ t h₂
  apply (abs_sub_le _ (∑ i, tally (cuts i) (binGap X)) _).trans
  rw [abs_sub_comm _ (gap k X)]
  apply (add_le_add bd (split.trans hs)).trans
  have hq : (↑(∑ i, q i : ℕ):ℝ) ≤ M*scale n :=
    le_trans (by exact_mod_cast (show (∑ i, q i) ≤ k+1 by omega)) upper
  have hpos : 0 < factor n := by linarith
  have hn' := hn.1
  have hd : 0 < scale n := by unfold scale root; positivity
  have eq : factor n*scale n = root n := by unfold scale; field_simp
  have b : 2*(↑(∑ i, q i : ℕ):ℝ)+scale n ≤ root n := by
    linarith [mul_le_mul_of_nonneg_right hf hd.le]
  linarith [mul_le_mul_of_nonneg_left b he.le]

end LocalData
end OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation.Width.Short
