module
public import HistogramAIC.LikelihoodBroadLimit
import Mathlib.Tactic

/-! The broad derivative on bins of small expected count.
See oracle/notes/likelihood-count.md, "Concentration on the price mesh in Lean". -/
open Set Real Filter
open scoped Topology NNReal
noncomputable section
@[expose] public section
namespace OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation.Width.Broad


open Rate PoissonGrid MeasureTheory

variable {n m c : ℕ} {X : Sample n} {a b l r s d B D τ Q J M : ℝ}

theorem tiny_slope {φ v : Map} (e : Bin X l r)
    (unit : ∀ z ∈ Icc l r, φ s z ∈ Icc (0:ℝ) 1)
    (speed : ∀ z ∈ Icc l r, |v s z| ≤ 2*B)
    (diff : |v s r-v s l| ≤ Q*(φ s r-φ s l))
    (hw : 0 < φ s r-φ s l) (width : φ s r-φ s l ≤ 2*(r-l)) :
    |slope X φ v l r s| ≤
      (binCount X l r:ℝ)*Q + n*(2*Q+2*B)*(2*(r-l)) + binCount X l r*(4*B) := by
  have hl := speed l ⟨le_rfl,e.lt.le⟩
  have hb : 0 ≤ B := by linarith [abs_nonneg (v s l)]
  have hq := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans diff) hw
  have hx := unit r ⟨e.lt.le,le_rfl⟩
  have hd : |density (φ s r)| ≤ 2 := by
    unfold density
    exact abs_le.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have ho (z) (hz : z ∈ Ioc l r) : |v s z/density (φ s z)| ≤ 4*B := by
    have hz' := Ioc_subset_Icc_self hz
    have hp : 1/2 ≤ density (φ s z) := by unfold density; linarith [(unit z hz').1]
    rw [abs_div,abs_of_pos (by linarith : 0 < density (φ s z)),div_le_iff₀ (by linarith)]
    nlinarith [speed z hz']
  unfold slope
  apply (abs_sub _ _).trans
  apply add_le_add _ (observed_bound X ho)
  apply (abs_add_le _ _).trans
  apply add_le_add
  · rw [abs_mul,abs_neg,abs_of_nonneg (Nat.cast_nonneg _),abs_div,abs_of_pos hw]
    exact mul_le_mul_of_nonneg_left ((div_le_iff₀ hw).mpr diff) (Nat.cast_nonneg _)
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply le_trans _ (mul_le_mul_of_nonneg_left width (by positivity : 0 ≤ 2*Q+2*B))
  rw [show density (φ s r)*v s r-density (φ s l)*v s l =
      density (φ s r)*(v s r-v s l)+(φ s r-φ s l)*v s l by unfold density; ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_pos hw]
  exact (add_le_add (mul_le_mul hd diff (abs_nonneg _) (by norm_num))
    (mul_le_mul_of_nonneg_left hl hw.le)).trans_eq (by ring)

def tinyCost (M J Q B : ℝ) :=
  (6*M+6*J)*Q + (2*Q+2*B)*(4*M) + (6*M+6*J)*(4*B)

variable [NeZero n]

theorem Initial.tiny (ord : Ordered X a) (w : Window X a b J) (hd : 0 < d)
    (init : Initial (plan n (binCount X a b) m c) X a b B D)
    (small : 18*τ ≤ 1) (budget : (D+36*B*τ)/d*τ ≤ 1/(n:ℝ))
    (hl : a ≤ l) (hr : r ≤ b) (e : Bin X l r) (tiny : Rate.mass n l r ≤ M)
    (left : allowed X a b l) (right : allowed X a b r) (hs : s ∈ Icc (-τ) τ) :
    let T := choose m c w.lt.le hd X
    |Variation.slope X (T.motion X) (speedAt T X) l r s| ≤
      tinyCost M J (stretch n d B D τ) B := by
  intro T
  let Q := stretch n d B D τ
  have hn : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have unit (z) (hz : z ∈ Icc l r) : T.motion X s z ∈ Icc (0:ℝ) 1 := by
    have ha : T.motion X s a = a := fixed _ w.lt.le hd X (.inl le_rfl) _
    have hb : T.motion X s b = b := fixed _ w.lt.le hd X (.inr le_rfl) _
    have mono := (T.mono X s).monotone
    exact ⟨w.left.trans (ha.symm.trans_le (mono (hl.trans hz.1))),
      (mono (hz.2.trans hr)).trans (hb.trans_le w.right)⟩
  have speed (z) (_ : z ∈ Icc l r) : |speedAt T X s z| ≤ 2*B :=
    init.velocity_bound ord.mono w.lt.le hd small hs _
  have diff : |speedAt T X s r-speedAt T X s l| ≤ Q*(T.motion X s r-T.motion X s l) :=
    (init.controlled ord.mono w.lt.le hd small).cut_speed ord w.lt.le hd hl e.lt hr left right hs
  have hp := sub_pos.mpr (T.mono X s e.lt)
  have hq := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans diff) hp
  have ht : Q*τ ≤ 1/2 := by
    unfold Q stretch
    linarith [(le_div_iff₀ hn).mp budget]
  have hw : T.motion X s r-T.motion X s l ≤ 2*(r-l) := by
    have hc := (init.cut_change ord w.lt.le hd small budget hl e.lt hr left right hs).1
    change |T.motion X s r-T.motion X s l-(r-l)| ≤ 2*Q*τ*(r-l) at hc
    linarith [(abs_le.mp hc).2,mul_le_mul_of_nonneg_right ht (sub_nonneg.mpr e.lt.le)]
  have hm : (n:ℝ)*(r-l) ≤ 2*M := by
    have hu : (r-l)/2 ≤ cdf r-cdf l := by unfold cdf; nlinarith [w.left,e.lt]
    unfold Rate.mass at tiny
    linarith [mul_le_mul_of_nonneg_left hu hn.le]
  have hk : (binCount X l r:ℝ) ≤ 6*M+6*J := by linarith [w.upper hl hr e.width]
  have hb := init.nonneg
  apply (tiny_slope e unit speed diff hp hw).trans
  unfold tinyCost
  apply add_le_add _ (mul_le_mul_of_nonneg_right hk (by positivity))
  apply add_le_add (mul_le_mul_of_nonneg_right hk hq)
  linarith [mul_le_mul_of_nonneg_left hm (show 0 ≤ 2*Q+2*B by positivity)]


def broadStretch (n : ℕ) :=
  stretch n (floorWeight n) (amplitude n) (increment n) (duration n)

namespace Growth

theorem tiny_rate {F : ℕ → ℝ} {p q : ℝ} (hF : Bound F p q) (hp : 0 < p) :
    Bound (fun n => tinyCost (F n) (scanLevel n) (broadStretch n) (amplitude n))
      (p-1/3) (q+51) := by
  have hk := (hF.scale 6).add ((level.scale 6).fit (.inl hp))
  have hQ : Bound broadStretch (-(1/3)) 51 := dilation.fit (by norm_num)
  have hb := (amp.fit (r:=-(1/3)) (s:=51) (by norm_num))
  refine Bound.add (Bound.add ?_ ?_) ?_
  · exact (hk.mul hQ).fit (.inr ⟨by ring,le_rfl⟩)
  · exact (((hQ.scale 2).add (hb.scale 2)).mul (hF.scale 4)).fit
      (.inr ⟨by ring,by linarith⟩)
  exact (hk.mul (hb.scale 4)).fit (.inr ⟨by ring,le_rfl⟩)

theorem tiny_limit {p : ℝ} (hp : 0 < p) (h : p < 1/3) :
    Tendsto (fun n : ℕ => tinyCost ((n:ℝ)^p) (scanLevel n) (broadStretch n) (amplitude n))
      atTop (𝓝 0) := by
  have hF : Bound (fun n => (n:ℝ)^p) p 0 := by simpa [mon] using monoBound p 0
  exact (tiny_rate hF hp).vanish (.inl (by linarith))

end Growth

def Tiny (n : ℕ) [NeZero n] (hd : 0 < floorWeight n) (X : Sample n) (M ε : ℝ) :=
  ∀ i : Fin (Pair.joins n+1),
    let Y := decode n (record i (draw n X))
    let T := choose (groupSize n) (cutoff n) ((equal_blocks _).2 i).le hd Y
    ∀ l r, start i ≤ l → r ≤ stop i → Bin Y l r → Rate.mass n l r ≤ M →
      allowed Y (start i) (stop i) l → allowed Y (start i) (stop i) r →
      ∀ s ∈ Icc (-(duration n)) (duration n),
        |slope Y (T.motion Y) (speedAt T Y) l r s| ≤ ε

theorem Ready.tiny {h : Sizes n} (ready : Ready n h.floor_pos X)
    (scan : Scan X n (scanLevel n)) {ε : ℝ}
    (cost : tinyCost M (scanLevel n) (broadStretch n) (amplitude n) ≤ ε) :
    Tiny n h.floor_pos X M ε := by
  intro i Y T l r hl hr e hm left right s hs
  have hw : stop i-start i = block n := Pair.block_width i
  have w := decode_window scan (scanLevel_pos (NeZero.pos n)).le
    (show 1/(n:ℝ) ≤ stop i-start i by rw [hw]; exact h.wide)
  exact ((ready i).1.tiny (decoded n i _) w h.floor_pos h.short h.budget
    hl hr e hm left right hs).trans cost

omit [NeZero n] in
theorem tiny_uniform {p ε : ℝ} (hp : 0 < p) (h : p < 1/3) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ hs : Sizes n,
    ∀ [NeZero n], ∃ E : Set (Sample n), MeasurableSet E ∧ (iid n).real E ≤ 2/(n:ℝ)^4 ∧
      ∀ X ∉ E, Regular X ∧ Scan X n (scanLevel n) ∧ Ready n hs.floor_pos X ∧
        Tiny n hs.floor_pos X ((n:ℝ)^p) ε := by
  filter_upwards [scheduled_event,(Growth.tiny_limit hp h).eventually (ge_mem_nhds hε)]
    with n he hc
  obtain ⟨hs,he⟩ := he
  refine ⟨hs,?_⟩
  intro hn
  obtain ⟨F,hF,hp,ha⟩ := he
  refine ⟨F,hF,hp,?_⟩
  intro X hx
  obtain ⟨reg,scan,ready⟩ := ha X hx
  exact ⟨reg,scan,ready,ready.tiny (h:=hs) scan hc⟩


omit [NeZero n] in
theorem polylog_cost (P : ℝ) :
    Tendsto (fun n : ℕ => tinyCost ((log n)^P) (scanLevel n) (broadStretch n) (amplitude n))
      atTop (𝓝 0) := by
  have hF : Growth.Bound (fun n => (log n)^P) 0 P := by
    simpa [Growth.mon] using Growth.monoBound 0 P
  exact (Growth.tiny_rate (hF.fit (r:=1/6) (s:=0) (by norm_num)) (by norm_num)).vanish
    (by norm_num)

omit [NeZero n] in
theorem polylog_uniform (P : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ h : Sizes n, ∀ [NeZero n], ∀ X : Sample n,
      Scan X n (scanLevel n) → Ready n h.floor_pos X → Tiny n h.floor_pos X ((log n)^P) ε := by
  filter_upwards [(polylog_cost P).eventually (ge_mem_nhds hε)] with n hc
  intro h hn X scan ready
  exact ready.tiny (h:=h) scan hc

end OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation.Width.Broad
