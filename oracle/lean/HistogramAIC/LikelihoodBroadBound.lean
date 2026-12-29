module
public import HistogramAIC.LikelihoodBroadTiny
import Mathlib.Tactic

/-! A uniform broad derivative bound without a lower mass cutoff.
See oracle/notes/likelihood-count.md, "Concentration on the price mesh in Lean". -/
open Set Real Filter
open scoped Topology NNReal
noncomputable section
@[expose] public section
namespace OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation.Width.Broad


open Rate PoissonGrid MeasureTheory


variable {n K c : ℕ} {X : Sample n} {a b l r J Q U R E s : ℝ} {v : Map}

private theorem product_le {D V N w : ℝ} (hn : 0 < N) (hw : 0 < w)
    (hv : 0 ≤ V) (hr : 0 ≤ R) (hq : 0 ≤ Q) (hj : 0 ≤ J)
    (speed : V ≤ 2*Q*w) (bridge : V ≤ 2*(R+D/N))
    (scan : D ≤ 19*J ∨ D^2 ≤ 49*J*N*w) :
    D*(V/w) ≤ 38*J*Q + 98*J + 2*N*Q*R := by
  rcases scan with h|h
  · have hh := mul_le_mul h ((div_le_iff₀ hw).mpr speed) (div_nonneg hv hw.le)
      (by positivity)
    linarith [show 0 ≤ N*Q*R by positivity]
  have he : N*V ≤ 2*N*R+2*D := by
    have he := mul_le_mul_of_nonneg_left bridge hn.le
    field_simp at he
    linarith
  have hi := mul_le_mul_of_nonneg_left he hv
  have hc := mul_le_mul_of_nonneg_left speed (show 0 ≤ N*R by positivity)
  rw [← mul_div_assoc,div_le_iff₀ hw]
  apply le_of_mul_le_mul_left _ hn
  linarith only [sq_nonneg (N*V-2*D),mul_le_mul_of_nonneg_left hi hn.le,
    mul_le_mul_of_nonneg_left hc hn.le,h,show 0 ≤ N*J*Q*w by positivity]

variable [NeZero n]

theorem Window.discrepancy_cases (w : Window X a b J)
    (hl : a ≤ l) (hr : r ≤ b) (e : Bin X l r) :
    |discrepancy X l r| ≤ 19*J ∨ |discrepancy X l r|^2 ≤ 49*J*n*(r-l) := by
  have hj := w.level
  have hc := w.upper hl hr e.width
  have hd : |discrepancy X l r| ≤ 2*√J*√(binCount X l r:ℝ)+J := w.basic hl hr e.width
  have hs : (√J*√(binCount X l r:ℝ))^2 = J*(binCount X l r:ℝ) := by
    rw [mul_pow,sq_sqrt hj,sq_sqrt (Nat.cast_nonneg _)]
  by_cases hu : (n:ℝ)*(r-l) ≤ J
  · left
    have hh : √J*√(binCount X l r:ℝ) ≤ 3*J := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [hs]
      linarith [mul_le_mul_of_nonneg_left (show (binCount X l r:ℝ) ≤ 9*J by linarith) hj]
    linarith
  right
  have hn := sub_pos.mpr e.lt
  have h₁ : √J*√(binCount X l r:ℝ) ≤ 3*√(J*n*(r-l)) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [hs,mul_pow,sq_sqrt (by positivity)]
    linarith [mul_le_mul_of_nonneg_left
      (show (binCount X l r:ℝ) ≤ 9*n*(r-l) by linarith) hj]
  have h₂ : J ≤ √(J*n*(r-l)) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_sqrt (by positivity)]
    linarith [mul_le_mul_of_nonneg_left (le_of_not_ge hu) hj]
  have h₃ := pow_le_pow_left₀ (abs_nonneg _)
    (show |discrepancy X l r| ≤ 7*√(J*n*(r-l)) by linarith) 2
  rw [mul_pow,sq_sqrt (by positivity)] at h₃
  linarith


def excessVelocity (v : ℝ → ℝ) (l r z : ℝ) := v z/density z-v l/density r

omit [NeZero n] in
theorem split_slope (e : Bin X l r) (hl : 0 ≤ l) (v : Map) (s : ℝ) :
    slope X (fun _ => id) v l r s =
      (n*(r-l)^2/2-discrepancy X l r) *
        ((v s r-v s l)/(r-l)+v s l/density r) -
        ∑ i, if X i ∈ Ioc l r then excessVelocity (v s) l r (X i) else 0 := by
  have hw := sub_pos.mpr e.lt
  have hd : 0 < density r := by unfold density; linarith [e.lt]
  have ho : (∑ i, if X i ∈ Ioc l r then excessVelocity (v s) l r (X i) else 0) =
      (∑ i, if X i ∈ Ioc l r then v s (X i)/density (X i) else 0) -
      (binCount X l r:ℝ)*(v s l/density r) := by
    unfold binCount
    push_cast
    rw [Finset.sum_mul,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    split <;> simp [excessVelocity]
  rw [ho]
  simp only [slope,id_eq,discrepancy,Rate.mass,cdf]
  field_simp
  unfold density
  ring

private theorem leading_bound (e : Bin X l r) (hl : 0 ≤ l) (hj : 0 ≤ J)
    (hU : |v s l| ≤ U) (hQ : |v s r-v s l| ≤ 2*Q*(r-l))
    (hR : |remainder X (v s) l r| ≤ R)
    (scan : |discrepancy X l r| ≤ 19*J ∨ |discrepancy X l r|^2 ≤ 49*J*n*(r-l))
    (he : |discrepancy X l r| ≤ E) :
    |(n*(r-l)^2/2-discrepancy X l r)*((v s r-v s l)/(r-l)+v s l/density r)| ≤
      38*J*Q + 98*J + 2*n*Q*R + n*(r-l)*(R+E/n) + (n*(r-l)^2+2*E)*U := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have hw := sub_pos.mpr e.lt
  have hr := (abs_nonneg _).trans hR
  have hu := (abs_nonneg _).trans hU
  have hq : 0 ≤ Q := by
    have := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hQ) hw
    linarith
  have hd : 1/2 ≤ density r := by unfold density; linarith [e.lt]
  have hp : 0 < density r := by linarith
  have hv : |v s r-v s l| ≤ 2*(R+|discrepancy X l r|/n) := by
    have hh := (abs_sub (remainder X (v s) l r) (discrepancy X l r/n)).trans
      (add_le_add hR le_rfl)
    rw [remainder,add_sub_cancel_right,abs_mul,abs_of_pos hp,abs_div,abs_of_pos hn] at hh
    linarith [mul_le_mul_of_nonneg_left hd (abs_nonneg (v s r-v s l))]
  have aux := product_le hn hw (abs_nonneg _) hr hq hj hQ hv scan
  have hx : |v s l/density r| ≤ 2*U := by
    rw [abs_div,abs_of_pos hp,div_le_iff₀ hp]
    nlinarith
  rw [abs_mul]
  apply (mul_le_mul (abs_sub _ _) (abs_add_le _ _) (abs_nonneg _)
    (add_nonneg (abs_nonneg _) (abs_nonneg _))).trans
  rw [abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)*(r-l)^2/2),abs_div,abs_of_pos hw]
  have he' : |v s r-v s l| ≤ 2*(R+E/n) := by
    apply hv.trans
    gcongr
  have eq : (n:ℝ)*(r-l)^2/2*(|v s r-v s l|/(r-l)) =
      n*(r-l)/2*|v s r-v s l| := by field_simp
  have he₁ := mul_le_mul_of_nonneg_left he' (show 0 ≤ (n:ℝ)*(r-l)/2 by positivity)
  have he₂ := mul_le_mul (add_le_add le_rfl he) hx (abs_nonneg _)
    (show 0 ≤ (n:ℝ)*(r-l)^2/2+E from add_nonneg (by positivity) ((abs_nonneg _).trans he))
  linarith only [eq,aux,he₁,he₂]


def slopeCost (n K : ℕ) (J Q R U : ℝ) :=
  let W := span n K J
  let F := error K J
  38*J*Q + 98*J + 2*n*Q*R + n*W*(R+F/n) + (n*W^2+2*F)*U +
    K*(4*R+12*U*W+4*(F/n))

theorem Window.slope_le (w : Window X a b J) (hc : binCount X a b ≤ c)
    (ha : a ≤ l) (hb : r ≤ b) (e : Bin X l r) (hk : binCount X l r ≤ K)
    (approx : ∀ t ∈ Icc l r, |v s t-centered X a b t| ≤ E)
    (speed : ∀ t ∈ Icc l r, |v s t| ≤ U) (diff : |v s r-v s l| ≤ 2*Q*(r-l)) :
    |slope X (fun _ => id) v l r s| ≤
      slopeCost n K J Q (localError n c J (b-a) (span n K J) E) U := by
  let R := localError n c J (b-a) (span n K J) E
  have hj := w.level
  have hn : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have hw := sub_pos.mpr e.lt
  have hW := w.length ha hb e.lt.le hk
  have hW' := hw.trans_le hW
  have hL := sub_pos.mpr w.lt
  have herr : 0 ≤ error K J := by unfold error; positivity
  have hn' : 0 ≤ noise n c J := by unfold noise error; positivity
  have hl := w.left.trans ha
  have hU := speed l ⟨le_rfl,e.lt.le⟩
  have hu := (abs_nonneg _).trans hU
  have rem (z) (hz : z ∈ Icc l r) : |remainder X (v s) l z| ≤ R := by
    apply (w.remainder_le hc ha hb approx hz).trans
    unfold R localError
    gcongr
  have hR := rem r ⟨e.lt.le,le_rfl⟩
  have hp := (abs_nonneg _).trans hR
  have hd (z) (hz : z ∈ Icc l r) : |discrepancy X l z| ≤ error K J := by
    unfold discrepancy
    rw [abs_sub_comm]
    apply w.err ha (hz.2.trans hb) hz.1
    rw [count_add X hz.1 hz.2] at hk
    omega
  rw [split_slope e hl]
  apply (abs_sub _ _).trans
  unfold slopeCost
  dsimp only
  apply add_le_add
  · apply (leading_bound e hl hj hU diff hR (w.discrepancy_cases ha hb e)
      (hd r ⟨e.lt.le,le_rfl⟩)).trans
    change _ ≤ _ + _ + _ + (n:ℝ)*span n K J*(R+error K J/n) + _
    gcongr
  have ho (z) (hz : z ∈ Ioc l r) :
      |excessVelocity (v s) l r z| ≤ 4*R+12*U*span n K J+4*(error K J/n) := by
    have hi := Ioc_subset_Icc_self hz
    have hf : 1/2 ≤ density r := by unfold density; linarith [e.lt]
    have hf' : 0 < density r := by linarith
    have hi' : 1/density r^2 ≤ 4 := (div_le_iff₀ (by positivity)).mpr (by nlinarith)
    rw [show excessVelocity (v s) l r z =
        obsError X (v s) l r z - discrepancy X l z/(n*density r^2) by
          unfold obsError excessVelocity; ring]
    apply (abs_sub _ _).trans
    apply add_le_add
    · apply (observation_error hl hz speed (rem z hi)).trans
      gcongr
    rw [abs_div,abs_of_pos (by positivity : 0 < (n:ℝ)*density r^2),show |discrepancy X l z| / (n*density r^2) =
      1/density r^2*(|discrepancy X l z|/n) by ring]
    exact mul_le_mul hi' (div_le_div_of_nonneg_right (hd z hi) hn.le)
      (by positivity) (by norm_num)
  apply (observed_bound X ho).trans
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) (by positivity)


def broadCost (n K : ℕ) :=
  let B := amplitude n
  let τ := duration n
  let J := scanLevel n
  let R := localError n (cutoff n) J (block n) (span n K J) (increment n+18*B*τ)
  freezeCost n K (broadStretch n) B τ + slopeCost n K J (broadStretch n) R (2*B)

namespace Growth

theorem broad_rate {W : ℝ} (hw : 1 ≤ W) :
    Bound (fun n => broadCost n (pathCap n W)) 0 1 := by
  have hk := path hw
  have he := err hk (by norm_num)
  have hs := span_rate hk (by norm_num)
  have hu := amp.scale 2
  have hr := local_rate hw
  have hq := dilation
  have hf := he.div invSample
  have h₁ := (hr.fit (r:=1/3-1) (s:=2/3) (by norm_num)).add (hf.fit (by norm_num))
  have h₂ := ((sample.mul hs.sq).fit (r:=1/3) (s:=2/3) (by norm_num)).add
    ((he.scale 2).fit (by norm_num))
  have h₃ := (((hr.scale 4).fit (r:=1/3-1) (s:=2/3) (by norm_num)).add
    (((hu.scale 12).mul hs).fit (by norm_num))).add ((hf.scale 4).fit (by norm_num))
  refine Bound.add ((freeze_rate hw).fit (by norm_num))
    (Bound.add (Bound.add (Bound.add (Bound.add (Bound.add ?_ ?_) ?_) ?_) ?_) ?_)
  · exact ((level.scale 38).mul hq).fit (by norm_num)
  · exact level.scale 98
  · exact (((sample.scale 2).mul hq).mul hr).fit (by norm_num)
  · exact ((sample.mul hs).mul h₁).fit (by norm_num)
  · exact (h₂.mul hu).fit (by norm_num)
  · exact (hk.mul h₃).fit (by norm_num)

theorem log_bound {W : ℝ} (hw : 1 ≤ W) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, broadCost n (pathCap n W) ≤ C*log n := by
  have h : (fun n => broadCost n (pathCap n W)) =O[atTop] mon 0 1 := broad_rate hw
  obtain ⟨C,hC,h⟩ := h.exists_pos
  refine ⟨C,hC,?_⟩
  filter_upwards [h.bound,pos] with n hn hp
  simpa [mon,Real.norm_of_nonneg hp.2.le] using (le_abs_self _).trans
    (show |broadCost n (pathCap n W)| ≤ C*‖mon 0 1 n‖ from hn)

end Growth


def PerBin (X : Sample n) (K : ℕ) (a b τ U : ℝ) (φ v : Map) :=
  ∀ l r, a ≤ l → r ≤ b → Bin X l r → binCount X l r ≤ K →
    allowed X a b l → allowed X a b r →
    ∀ s ∈ Icc (-τ) τ, |slope X φ v l r s| ≤ U

omit [NeZero n] in
theorem PerBin.sum {φ : Map} {τ : ℝ} {k : ℕ} {z : ℝ} {p : List (ℝ × ℝ)}
    (h : PerBin X K a b τ U φ v) (path : Chain X K l r k z p)
    (hl : a ≤ l) (hr : r ≤ b) (left : allowed X a b l) (right : allowed X a b r)
    (hs : s ∈ Icc (-τ) τ) :
    |sumOn p (slope X φ v) s| ≤ U*k := by
  induction path with
  | single e c => simpa [sumOn] using h _ _ hl hr e c left right s hs
  | cons e c o tail ih =>
    have cut : allowed X a b _ := Or.inr (Or.inr o)
    have ht := ih (hl.trans e.lt.le) hr cut right
    simp only [sumOn,List.map_cons,List.sum_cons] at ht ⊢
    exact (abs_add_le _ _).trans ((add_le_add
      (h _ _ hl (tail.lt.le.trans hr) e c left cut s hs) ht).trans_eq (by push_cast; ring))

theorem Ready.per_bin {h : Sizes n} (ready : Ready n h.floor_pos X)
    (reg : Regular X) (scan : Scan X n (scanLevel n)) (i : Fin (Pair.joins n+1))
    (bound : broadCost n K ≤ U) :
    let Y := decode n (record i (draw n X))
    let T := choose (groupSize n) (cutoff n) ((equal_blocks _).2 i).le h.floor_pos Y
    PerBin Y K (start i) (stop i) (duration n) U (T.motion Y) (speedAt T Y) := by
  intro Y T l r hl hr e hk left right s ht
  have hw : stop i-start i = block n := Pair.block_width i
  have w := decode_window scan (scanLevel_pos (NeZero.pos n)).le
    (show 1/(n:ℝ) ≤ stop i-start i by rw [hw]; exact h.wide)
  have hc := w.block_cap (c:=cutoff n) (by rw [hw]; exact h.cutoff_bound)
  obtain ⟨init,_,active⟩ := ready i
  have ord := decoded n i (draw n X)
  have vel (t) (_ : t ∈ Icc l r) : |speedAt T Y s t| ≤ 2*amplitude n :=
    init.velocity_bound ord.mono w.lt.le h.floor_pos h.short ht (T.motion Y s t)
  have approx (t) (hz : t ∈ Icc l r) :
      |speedAt T Y s t-centered Y (start i) (stop i) t| ≤
        increment n + 18*amplitude n*duration n := by
    have H := w.approx ord (show 0 < groupSize n by linarith [h.four])
      (decode_strict reg i) hc h.floor_pos init h.short ht (Icc_subset_Icc hl hr hz) (active s ht)
    rw [hw] at H
    exact H
  have diff : |speedAt T Y s r-speedAt T Y s l| ≤
      broadStretch n*(T.motion Y s r-T.motion Y s l) :=
    (init.controlled ord.mono w.lt.le h.floor_pos h.short).cut_speed ord w.lt.le
      h.floor_pos hl e.lt hr left right ht
  have hn' := h.pos
  have hq := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans diff)
    (sub_pos.mpr (T.mono Y s e.lt))
  have small : broadStretch n*duration n ≤ 1/2 := by
    unfold broadStretch stretch
    have := (le_div_iff₀ hn').mp h.budget
    unfold amplitude increment
    linarith
  have width : T.motion Y s r-T.motion Y s l ≤ 2*(r-l) := by
    have hh := (init.cut_change ord w.lt.le h.floor_pos h.short h.budget
      hl e.lt hr left right ht).1
    change |T.motion Y s r-T.motion Y s l-(r-l)| ≤ 2*broadStretch n*duration n*(r-l) at hh
    linarith [(abs_le.mp hh).2,mul_le_mul_of_nonneg_right small (sub_nonneg.mpr e.lt.le)]
  have est := w.slope_le hc hl hr e hk approx vel
    (Q:=broadStretch n) (diff.trans ((mul_le_mul_of_nonneg_left width hq).trans_eq (by ring)))
  rw [hw] at est
  apply le_trans _ bound
  rw [← sub_add_cancel (slope Y (T.motion Y) (speedAt T Y) l r s)
    (slope Y (fun _ => id) (speedAt T Y) l r s)]
  apply (abs_add_le _ _).trans
  unfold broadCost
  apply add_le_add _ est
  apply (ready.freeze (h:=h) i l r hl e.lt hr left right s ht).trans
  have := h.time
  unfold freezeCost broadStretch
  gcongr


omit [NeZero n] in
theorem speed_event {W : ℝ} (hw : 1 ≤ W) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∃ hs : Sizes n,
    ∀ [NeZero n], ∃ E : Set (Sample n), MeasurableSet E ∧ (iid n).real E ≤ 2/(n:ℝ)^4 ∧
      ∀ X ∉ E, Regular X ∧ Scan X n (scanLevel n) ∧ Ready n hs.floor_pos X ∧
      ∀ i : Fin (Pair.joins n+1),
        let Y := decode n (record i (draw n X))
        let T := choose (groupSize n) (cutoff n) ((equal_blocks _).2 i).le hs.floor_pos Y
        PerBin Y (pathCap n W) (start i) (stop i) (duration n) (C*log n)
          (T.motion Y) (speedAt T Y) ∧
        Speed Y (pathCap n W) (start i) (stop i) (duration n) (C*log n) 0
          (T.motion Y) (speedAt T Y) := by
  obtain ⟨C,hC,hb⟩ := Growth.log_bound hw
  refine ⟨C,hC,?_⟩
  filter_upwards [scheduled_event,hb] with n he hc
  obtain ⟨hs,he⟩ := he
  refine ⟨hs,?_⟩
  intro hn
  obtain ⟨F,hF,hp,ha⟩ := he
  refine ⟨F,hF,hp,?_⟩
  intro X hx
  obtain ⟨reg,scan,ready⟩ := ha X hx
  refine ⟨reg,scan,ready,?_⟩
  intro i Y T
  have per := ready.per_bin (h:=hs) reg scan i hc
  refine ⟨per,hs.time,mul_nonneg hC.le (log_pos hs.sample).le,le_rfl,T.zero Y,
    fun t _ => T.mono Y t,?_,?_,fun t _ z _ => T.deriv Y z t,?_⟩
  · exact fun t _ => fixed _ ((equal_blocks _).2 i).le hs.floor_pos Y (.inl le_rfl) t
  · exact fun t _ => fixed _ ((equal_blocks _).2 i).le hs.floor_pos Y (.inr le_rfl) t
  intro k z p path t ht
  rw [add_zero]
  exact per.sum path le_rfl le_rfl (.inl rfl) (.inr (.inl rfl)) ht

end OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation.Width.Broad
