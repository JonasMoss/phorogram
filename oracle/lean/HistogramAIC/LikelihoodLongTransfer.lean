module
public import HistogramAIC.LikelihoodLongGrid
import Mathlib.Tactic

/-! Transfer long bin deviances to the inner grid.
See oracle/notes/likelihood-count.md, "Concentration on the price mesh in Lean". -/
open Set Real Filter
open scoped Topology NNReal
noncomputable section
@[expose] public section
namespace OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation.Width.Short

open Rate PoissonGrid Broad

namespace LongGrid

variable {n : ℕ} {X : Sample n} {l r x y Y W : ℝ}

structure Fine (n : ℕ) : Prop where
  base : Sizes n
  one : 1 ≤ level n
  room : 8*mesh n ≤ longWidth n
  dense : scanLevel n ≤ n*mesh n
  test : level n ≤ n*mesh n
  thin : scanLevel n*mesh n ≤ longWidth n

theorem fine : ∀ᶠ n : ℕ in atTop, Fine n := by
  have he := (((Growth.level.scale 48).mul inverse).div Growth.invSample).vanish (by norm_num)
  filter_upwards [sizes,he.eventually (ge_mem_nhds zero_lt_one)] with n h ha
  have hn := h.pos
  have hl := h.logLarge
  have hj := h.level
  have hm := positive h
  have hu : 48*scanLevel n ≤ n*mesh n := by
    change 48*scanLevel n*(mesh n)⁻¹/n ≤ 1 at ha
    rw [← div_eq_mul_inv,div_le_iff₀ hn,div_le_iff₀ hm] at ha
    linarith
  have hp : 0 < log n := by linarith
  have hb : (log n)^2 ≤ (log n)^6 := pow_le_pow_right₀ (by linarith) (by decide)
  have hw : longWidth n = mesh n*(log n)^6 := by
    unfold mesh
    rw [div_mul_cancel₀ _ (by positivity)]
  have ht : log n ≤ scanLevel n := by
    unfold scanLevel
    rw [log_mul (by norm_num) (by positivity),log_pow]
    push_cast
    linarith [log_nonneg (show (1:ℝ) ≤ 507 by norm_num)]
  refine ⟨h,?_,?_,by linarith,?_,?_⟩
  · have := log_le_log (exp_pos 1) (by linarith [exp_one_lt_d9] : exp 1 ≤ log n)
    rw [log_exp] at this
    unfold level
    linarith
  · rw [hw,mul_comm]
    exact mul_le_mul_of_nonneg_left (by nlinarith) hm.le
  · unfold level
    linarith [log_le_sub_one_of_pos hp]
  · rw [hw,mul_comm (scanLevel n)]
    exact mul_le_mul_of_nonneg_left (by nlinarith) hm.le

theorem residual {J k M : ℝ} (hj : 1 ≤ J)
    (hm : J*J ≤ M) (hc : J*k ≤ 9*M) :
    2*√J*√k + 6*J + 4 ≤ 16*√M := by
  have hp : 0 ≤ J := by linarith
  have ht : J ≤ √M := by rw [Real.le_sqrt hp (by nlinarith),sq]; exact hm
  have ha : √J*√k ≤ 3*√M := by
    rw [← sqrt_mul hp]
    have he := sqrt_le_sqrt hc
    rwa [sqrt_mul (by norm_num : (0:ℝ) ≤ 9),show √(9:ℝ) = 3 by norm_num] at he
  linarith

theorem center {J k z : ℝ} (hj : 1 ≤ J) (hk : 0 ≤ k)
    (hz : 0 < z) (hu : z ≤ Y) (hy : J ≤ Y) (hd : Rate.dev k z ≤ J) :
    |k-z| ≤ 16*√(J*Y) := by
  have hp : 0 ≤ J := by linarith
  have he := dev_error hk hz le_rfl hp hd
  have hc : k ≤ 9*Y := by
    nlinarith [(abs_le.mp he).2,sq_nonneg (2*√J-√k),sq_sqrt hp,sq_sqrt hk]
  apply he.trans
  have hb := residual (k:=k) hj (mul_le_mul_of_nonneg_left hy hp)
    (by linarith [mul_le_mul_of_nonneg_left hc hp])
  linarith

theorem quadratic {k : ℝ} (hk : 0 < k) (hy : 0 < Y)
    (hd : |k-Y| ≤ 48*√(level n*Y)) (ht : 1 ≤ level n) :
    Rate.dev k Y ≤ 2304*level n := by
  have he := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hk hy)) hk.le
  unfold Rate.dev
  apply le_trans (b:=k*(k/Y-1)+Y-k) (by linarith)
  have hs := pow_le_pow_left₀ (abs_nonneg _) hd 2
  rw [sq_abs,mul_pow,sq_sqrt (mul_nonneg (by linarith) hy.le)] at hs
  field_simp
  linarith


variable [NeZero n]

theorem strip (h : Fine n) (w : Window X 0 1 (scanLevel n))
    (hl : 0 ≤ l) (hr : r ≤ 1) (hw : r-l = mesh n)
    (hx : l ≤ x) (hy : y ≤ r) (ho : x ≤ y) (hm : n*longWidth n ≤ Y) :
    |(binCount X x y:ℝ)-Rate.mass n x y| ≤ 16*√(level n*Y) := by
  have hn := h.base.pos
  have hj := h.base.level.1
  have hp := positive h.base
  have he := w.upper hl hr ((div_le_iff₀ hn).mpr (by rw [hw]; linarith [h.dense]))
  rw [hw] at he
  have hk : binCount X x y ≤ binCount X l r := by
    rw [count_add X hx (ho.trans hy),count_add X ho hy]
    omega
  rw [abs_sub_comm]
  apply (w.err (hl.trans hx) (hy.trans hr) ho hk).trans
  have hz : 0 ≤ Y := by linarith [mul_le_mul_of_nonneg_left h.room hn.le,mul_pos hn hp]
  have hs : scanLevel n*(n*mesh n) ≤ level n*Y := by
    linarith [mul_le_mul_of_nonneg_left h.thin hn.le,mul_le_mul_of_nonneg_right h.one hz]
  exact residual hj (le_trans (mul_le_mul_of_nonneg_left h.dense w.level) hs)
    (by have hh : (binCount X l r:ℝ) ≤ 9*(n*mesh n) := by linarith [h.dense]
        linarith [mul_le_mul_of_nonneg_left hh w.level])

theorem transfer (h : Fine n) (w : Window X 0 1 (scanLevel n))
    (hl : 0 ≤ l) (hr : r ≤ 1) (e : Bin X l r)
    (long : 2*n*longWidth n ≤ Rate.mass n l r)
    (hx : l ≤ x) (hx' : x ≤ l+mesh n) (hy : y ≤ r) (hy' : r ≤ y+mesh n)
    (hxy : x < y) (low : excess X x y ≤ level n) :
    excess X l r ≤ 2304*level n := by
  have hn := h.base.pos
  have hm := positive h.base
  have hw : longWidth n ≤ r-l := by
    have ha : cdf r-cdf l ≤ 2*(r-l) := by unfold cdf; nlinarith [e.lt]
    unfold Rate.mass at long
    apply le_of_mul_le_mul_left _ hn
    linarith [mul_le_mul_of_nonneg_left ha hn.le]
  have ht := mul_le_mul_of_nonneg_left h.room hn.le
  have hu : n*longWidth n ≤ Rate.mass n l r := by linarith [mul_pos hn hm]
  have ha := strip h w hl (r:=l+mesh n) (by linarith [h.room]) (by ring)
    le_rfl hx' hx hu
  have hb := strip h w (l:=r-mesh n) (by linarith [h.room]) hr (by ring)
    (by linarith : r-mesh n ≤ y) le_rfl hy hu
  have hp : 0 < Rate.mass n x y := mul_pos hn (sub_pos.mpr
    (strictMonoOn_cdf ⟨hl.trans hx,hxy.le.trans (hy.trans hr)⟩
      ⟨(hl.trans hx).trans hxy.le,hy.trans hr⟩ hxy))
  have hz : Rate.mass n x y ≤ Rate.mass n l r := by
    apply mul_le_mul_of_nonneg_left _ hn.le
    exact sub_le_sub (strictMonoOn_cdf.monotoneOn ⟨by linarith,by linarith⟩
      ⟨by linarith,hr⟩ hy) (strictMonoOn_cdf.monotoneOn ⟨hl,by linarith⟩
        ⟨by linarith,by linarith⟩ hx)
  have hc := center h.one (Nat.cast_nonneg (α:=ℝ) (binCount X x y)) hp hz
    (by linarith [h.test,mul_pos hn hm]) low
  apply quadratic (by exact_mod_cast (show 0 < binCount X l r from e.count)) (hp.trans_le hz) _ h.one
  rw [count_add X hx (hxy.le.trans hy),count_add X hxy.le hy]
  push_cast
  have eq : Rate.mass n l r = Rate.mass n l x + Rate.mass n x y + Rate.mass n y r := by
    unfold Rate.mass
    ring
  rw [abs_le] at ha hb hc ⊢
  constructor <;> linarith


def bad (X : Sample n) (l r : ℝ) : ℝ :=
  if 2*n*longWidth n ≤ Rate.mass n l r ∧ 2304*level n < excess X l r then 1 else 0

theorem charge (h : Fine n) (w : Window X 0 1 (scanLevel n))
    (hl : 0 ≤ l) (hr : r ≤ 1) (e : Bin X l r) (c : cap X (pathCap n W) l r) :
    bad X l r ≤ paid X W l r := by
  unfold bad
  split
  case isFalse =>
    apply Finset.sum_nonneg
    intro i _
    split
    · exact indicator_nonneg (fun _ _ => zero_le_one) _
    exact le_rfl
  rename_i hu
  have hn := h.base.pos
  have hm := positive h.base
  have hw : longWidth n ≤ r-l := by
    have ha : cdf r-cdf l ≤ 2*(r-l) := by unfold cdf; nlinarith [e.lt]
    have ht := hu.1
    unfold Rate.mass at ht
    apply le_of_mul_le_mul_left _ hn
    linarith [mul_le_mul_of_nonneg_left ha hn.le]
  obtain ⟨i,hx,hx',hy,hy',hxy⟩ := inward h.base hl hr (by linarith [h.room])
    (show r-l ≤ Strip.radius n W from w.length hl hr e.lt.le c)
  apply one i ⟨hx.trans_lt hxy,hy⟩
  have ha := hl.trans hx
  have hb := hy.trans hr
  have he : linearLaw.real (Ioc (left i) (right i)) = cdf (right i)-cdf (left i) := by
    rw [affine_mass ha hxy.le hb]
    unfold cdf density
    ring
  have hz := Bisect.filled w h.base.level.1 ha hb
    (by have hh : 4*mesh n ≤ right i-left i := by linarith [h.room]
        linarith [h.dense,mul_le_mul_of_nonneg_left hh hn.le])
  unfold tests alarm
  rw [he]
  refine ⟨mul_pos hn (sub_pos.mpr (strictMonoOn_cdf ⟨ha,hxy.le.trans hb⟩
    ⟨ha.trans hxy.le,hb⟩ hxy)),hz.count,?_⟩
  exact le_of_not_gt (fun hlow => hu.2.not_ge
    (transfer h w hl hr e hu.1 hx hx' hy hy' hxy hlow.le))

theorem path_bound {m : ℕ} {a : List Slack.Edge} {s : ℝ}
    (h : Fine n) (w : Window X 0 1 (scanLevel n))
    (hl : 0 ≤ l) (hr : r ≤ 1) (q : Chain X (pathCap n W) l r m s a) :
    tally a (bad X) ≤ paid X W l r := by
  induction q with
  | single e c => simpa [tally] using charge h w hl hr e c
  | cons e c _ t ih =>
    rw [← LongGrid.split e.lt.le t.lt.le]
    simpa only [tally,List.map_cons,List.sum_cons] using add_le_add
      (charge h w hl (t.lt.le.trans hr) e c) (ih (hl.trans e.lt.le) hr)

open MeasureTheory

theorem uniform (hw : 1 ≤ W) : ∀ᶠ n : ℕ in atTop,
    ∃ F : Set (Sample n), MeasurableSet F ∧ (iid n).real F ≤ 1/(log n)^4 ∧
      ∀ [NeZero n], ∀ X ∉ F, Window X 0 1 (scanLevel n) →
        ∀ (j : ℕ) (q : Fin (j+1) → ℕ) (s : Fin (j+1) → ℝ) (a : Fin (j+1) → List Slack.Edge),
          (∀ i, Chain X (pathCap n W) (start i) (stop i) (q i) (s i) (a i)) →
          ∑ i, tally (a i) (bad X) ≤ scale n/(log n)^10 := by
  filter_upwards [fine,event hw] with n h he
  obtain ⟨F,hF,hp,hu⟩ := he
  refine ⟨F,hF,hp,?_⟩
  intro inst X hX w j q s a paths
  exact (Finset.sum_le_sum (fun i _ => path_bound h w ((equal_blocks j).1.lo i)
    ((equal_blocks j).1.hi i) (paths i))).trans (across.trans (hu X hX))

end LongGrid
end OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation.Width.Short
