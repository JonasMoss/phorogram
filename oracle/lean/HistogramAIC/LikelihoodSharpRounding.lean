module
public import HistogramAIC.LikelihoodIsolated
import Mathlib.Tactic

/-! Additive deviance loss under inward rounding.
See oracle/notes/likelihood-count.md, "Concentration on the price mesh in Lean". -/
open Set Real Filter
open scoped Topology NNReal
noncomputable section
@[expose] public section
namespace OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation.Width.Short

open Rate PoissonGrid Broad

namespace Sharp

variable {n : ℕ} {X : Sample n} {l r x y J d Y k v z t : ℝ}

theorem dominated (hk : 0 < k) (hy : 0 < Y) (hv : 0 < v) :
    Rate.tilt v k Y ≤ Rate.dev k Y := by
  have hp := div_pos hk hy
  have he := log_le_sub_one_of_pos (div_pos hv hp)
  rw [log_div hv.ne' hp.ne'] at he
  have hu := mul_le_mul_of_nonneg_left he hk.le
  rw [mul_sub,mul_sub,mul_one,show k*(v/(k/Y)) = v*Y by field_simp] at hu
  unfold Rate.tilt Rate.dev
  linarith

theorem log_bound (hk : 0 < k) (hy : 0 < Y) (h : Y ≤ 2*k) :
    |log (k/Y)| * Y ≤ 2*|k-Y| := by
  have ha := log_le_sub_one_of_pos (div_pos hk hy)
  have hb := log_le_sub_one_of_pos (div_pos hy hk)
  rw [← inv_div,log_inv] at hb
  rw [show |log (k/Y)| * Y = |log (k/Y)*Y| by rw [abs_mul,abs_of_pos hy],abs_le]
  constructor
  · have hc : -log (k/Y)*k ≤ Y-k := by
      have := mul_le_mul_of_nonneg_right hb hk.le
      rw [sub_mul,inv_div,div_mul_cancel₀ _ hk.ne'] at this
      linarith
    by_cases hx : 0 ≤ log (k/Y)
    · linarith [mul_nonneg hx hy.le,abs_nonneg (k-Y)]
    linarith [mul_le_mul_of_nonpos_left h (le_of_not_ge hx),neg_le_abs (k-Y)]
  · have := mul_le_mul_of_nonneg_right ha hy.le
    rw [sub_mul,div_mul_cancel₀ _ hy.ne'] at this
    linarith [le_abs_self (k-Y),abs_nonneg (k-Y)]

theorem strip_cost (hj : 1 ≤ J) (hk : 0 < k) (hy : 0 < Y)
    (hd : Rate.dev k Y ≤ J) (ht : J ≤ t) (hw : 1048576*J^2*t ≤ Y)
    (hz : 0 ≤ z) {u : ℝ} (hu : |u-z| ≤ 16*√(J*t)) :
    Rate.tilt (k/Y) u z ≤ 1/2 := by
  have hp : 0 < J := by linarith
  have ht' : 0 < t := by linarith
  have h₁ : 1024*J ≤ Y := by
    have he := mul_le_mul_of_nonneg_left (show 1 ≤ t by linarith) (sq_nonneg J)
    nlinarith
  have h₂ := LongGrid.center hj hk.le hy le_rfl (by linarith) hd
  have h₃ : 32*√(J*Y) ≤ Y := by
    have hs := sq_sqrt (mul_pos hp hy).le
    nlinarith [mul_le_mul_of_nonneg_right h₁ hy.le, sqrt_nonneg (J*Y)]
  have h₄ := log_bound hk hy (by linarith [(abs_le.mp h₂).1])
  have he : 1024*(√(J*Y)*√(J*t)) ≤ Y := by
    rw [← sqrt_mul (mul_pos hp hy).le]
    have hs := sq_sqrt (mul_nonneg (mul_pos hp hy).le (mul_pos hp ht').le)
    nlinarith [mul_le_mul_of_nonneg_right hw hy.le,sqrt_nonneg (J*Y*(J*t))]
  have ha := mul_le_mul (h₄.trans (mul_le_mul_of_nonneg_left h₂ (by norm_num : (0:ℝ) ≤ 2)))
    hu (abs_nonneg _) (by positivity)
  have hb : log (k/Y)*(u-z) ≤ 1/2 := by
    apply le_of_mul_le_mul_right _ hy
    linarith [mul_le_mul_of_nonneg_right (show log (k/Y)*(u-z) ≤ |log (k/Y)| * |u-z|
      by rw [← abs_mul]; exact le_abs_self _) hy.le]
  unfold Rate.tilt
  linarith [mul_le_mul_of_nonneg_right (log_le_sub_one_of_pos (div_pos hk hy)) hz]


variable [NeZero n]

theorem strip (w : Window X 0 1 J) (hj : 1 ≤ J) (hd : J ≤ n*d)
    (hl : 0 ≤ l) (hr : r ≤ 1) (hw : r-l = d)
    (hx : l ≤ x) (hy : y ≤ r) (ho : x ≤ y) :
    |(binCount X x y:ℝ)-Rate.mass n x y| ≤ 16*√(J*(n*d)) := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have he := w.upper hl hr ((div_le_iff₀ hn).mpr (by rw [hw]; linarith))
  rw [hw] at he
  have hk : binCount X x y ≤ binCount X l r := by
    rw [count_add X hx (ho.trans hy),count_add X ho hy]
    omega
  rw [abs_sub_comm]
  apply (w.err (hl.trans hx) (hy.trans hr) ho hk).trans
  have hh : (binCount X l r:ℝ) ≤ 9*(n*d) := by linarith
  exact LongGrid.residual hj (mul_le_mul_of_nonneg_left hd w.level)
    (by linarith [mul_le_mul_of_nonneg_left hh w.level])

theorem positive (hl : 0 ≤ l) (hr : r ≤ 1) (h : l < r) :
    0 < Rate.mass n l r := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  exact mul_pos hn (sub_pos.mpr (strictMonoOn_cdf ⟨hl,h.le.trans hr⟩ ⟨hl.trans h.le,hr⟩ h))

theorem nonneg (hl : 0 ≤ l) (hr : r ≤ 1) (h : l ≤ r) :
    0 ≤ Rate.mass n l r := by
  rcases h.eq_or_lt with h|h
  · simp [Rate.mass,h]
  exact (positive hl hr h).le

theorem transfer (w : Window X 0 1 J) (hj : 1 ≤ J) (hd : J ≤ n*d)
    (hl : 0 ≤ l) (hr : r ≤ 1) (e : Bin X l r)
    (hw : 8*d ≤ r-l) (hm : 1048576*J^2*(n*d) ≤ Rate.mass n l r)
    (hx : l ≤ x) (hx' : x ≤ l+d) (hy : y ≤ r) (hy' : r ≤ y+d) :
    Bin X x y ∧ excess X l r ≤ excess X x y + 1 := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have hp : 0 < d := pos_of_mul_pos_right (by linarith : 0 < (n:ℝ)*d) hn.le
  have ha := hl.trans hx
  have hb := hy.trans hr
  have he := Bisect.filled w hj ha hb
    (by linarith [mul_le_mul_of_nonneg_left (by linarith : 4*d ≤ y-x) hn.le])
  refine ⟨he,?_⟩
  have hk : 0 < (binCount X l r:ℝ) := by exact_mod_cast (show 0 < binCount X l r from e.count)
  have hz := positive (n:=n) hl hr e.lt
  have hs := w.scan l r hl hr e.width
  have h₁ := strip_cost hj hk hz hs hd hm (nonneg (n:=n) hl (he.lt.le.trans hb) hx)
    (strip w hj hd hl (r:=l+d) (by linarith) (by ring) le_rfl hx' hx)
  have h₂ := strip_cost hj hk hz hs hd hm (nonneg (n:=n) (ha.trans he.lt.le) hr hy)
    (strip w hj hd (l:=r-d) (by linarith) hr (by ring) (by linarith) le_rfl hy)
  have h₃ := dominated (by exact_mod_cast (show 0 < binCount X x y from he.count) :
    0 < (binCount X x y:ℝ)) (positive (n:=n) ha hb he.lt) (div_pos hk hz)
  have h₄ := LongGrid.exact_tilt (k:=(binCount X l r:ℝ)) hz
  have eq : (binCount X l r:ℝ) = binCount X l x + (binCount X x y:ℝ) + binCount X y r := by
    rw [count_add X hx (he.lt.le.trans hy),count_add X he.lt.le hy]
    push_cast
    ring
  have em : Rate.mass n l r = Rate.mass n l x + Rate.mass n x y + Rate.mass n y r := by
    unfold Rate.mass
    ring
  unfold excess
  rw [← h₄]
  unfold Rate.tilt at h₁ h₂ h₃ ⊢
  linarith [congrArg (fun a => a*log ((binCount X l r:ℝ)/Rate.mass n l r)) eq,
    congrArg (fun a => (1-(binCount X l r:ℝ)/Rate.mass n l r)*a) em]


def levels (n : ℕ) := ⌊log n⌋₊+1
def nodes (n D : ℕ) := ⌊6*n*size n 6/size n D⌋₊+1
def spans (n : ℕ) := ⌊3*size n 6⌋₊+1
def mesh (n i : ℕ) := exp i / (n*size n 6)
abbrev Index (n D : ℕ) := Fin (levels n) × Fin (nodes n D) × Fin (spans n)

variable {D : ℕ}

def left (i : Index n D) := (i.2.1.val:ℝ)*mesh n i.1.val
def right (i : Index n D) := left i + i.2.2.val*mesh n i.1.val

omit [NeZero n] in
theorem index (hl : 0 ≤ l) (hr : r ≤ 1) (hp : 0 < d)
    (hw : 2*d ≤ r-l) (hd : r-l ≤ 3*size n 6*d)
    (ha : 1 ≤ 6*n*size n 6/size n D*d) (i : Fin (levels n)) (eq : d = mesh n i.val) :
    ∃ z : Index n D, l ≤ left z ∧ left z ≤ l+d ∧ right z ≤ r ∧ r ≤ right z+d := by
  let j := ⌈l/d⌉₊
  have hj : l ≤ (j:ℝ)*d := (div_le_iff₀ hp).mp (Nat.le_ceil _)
  have hu : (j:ℝ)*d ≤ l+d := by
    have he := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (div_nonneg hl hp.le)) hp
    rw [add_mul,div_mul_cancel₀ _ hp.ne'] at he
    unfold j
    linarith
  have hj' : j < nodes n D := Nat.lt_succ_of_le (Nat.le_floor
    (le_of_mul_le_mul_right (by linarith) hp))
  let k := ⌊(r-j*d)/d⌋₊
  have hk : (k:ℝ)*d ≤ r-j*d := (le_div_iff₀ hp).mp (Nat.floor_le (div_nonneg (by linarith) hp.le))
  have hv := (div_lt_iff₀ hp).mp (Nat.lt_floor_add_one ((r-j*d)/d))
  change r-j*d < ((k:ℝ)+1)*d at hv
  have hk' : k < spans n := Nat.lt_succ_of_le (Nat.le_floor
    (le_of_mul_le_mul_right (by linarith) hp))
  refine ⟨(i,⟨j,hj'⟩,⟨k,hk'⟩),?_⟩
  simp only [right,left,← eq]
  exact ⟨hj,hu,by linarith,by linarith⟩

theorem rounded (hs : Sizes n) (hD : 8 ≤ D) (w : Window X 0 1 (scanLevel n))
    (hl : 0 ≤ l) (hr : r ≤ 1) (e : Bin X l r) (hy : size n D ≤ Rate.mass n l r) :
    ∃ z : Index n D, l ≤ left z ∧ right z ≤ r ∧ Bin X (left z) (right z) ∧
      excess X l r ≤ excess X (left z) (right z) + 1 := by
  have hn := hs.pos
  have hg := hs.logLarge
  have hl₀ : 1 ≤ log n := by linarith
  have H : 0 < log n := by linarith
  have hk : 0 < size n 6 := by unfold size; positivity
  have hq : 0 < size n D := by unfold size; positivity
  let u := (n:ℝ)*(r-l)
  have hu : 1 ≤ u := by unfold u; linarith [(div_le_iff₀ hn).mp e.width]
  have hp : 0 < u := by linarith
  let m := ⌊log u⌋₊
  have hm : (m:ℝ) ≤ log u := Nat.floor_le (log_nonneg hu)
  have hmn : m < levels n := Nat.lt_succ_of_le (Nat.le_floor (hm.trans
    (log_le_log hp (by unfold u; nlinarith))))
  have lo : exp m ≤ u := by simpa [exp_log hp] using exp_le_exp.mpr hm
  have hi : u ≤ 3*exp m := by
    have ht := exp_lt_exp.mpr (Nat.lt_floor_add_one (log u))
    rw [exp_log hp,exp_add] at ht
    change u < exp m*exp 1 at ht
    nlinarith [exp_pos (m:ℝ),exp_one_lt_d9]
  let d := mesh n m
  have hd : 0 < d := by unfold d mesh; positivity
  have eq : exp m = n*size n 6*d := by unfold d mesh; field_simp
  have h₁ : u/2 ≤ Rate.mass n l r := by
    have ha : (r-l)/2 ≤ cdf r-cdf l := by unfold cdf; nlinarith [e.lt]
    unfold u Rate.mass
    linarith [mul_le_mul_of_nonneg_left ha hn.le]
  have h₂ : Rate.mass n l r ≤ 2*u := by
    have ha : cdf r-cdf l ≤ 2*(r-l) := by unfold cdf; nlinarith [e.lt]
    unfold u Rate.mass
    linarith [mul_le_mul_of_nonneg_left ha hn.le]
  have hw : 8*d ≤ r-l := by
    have ha : 8 ≤ size n 6 := by
      have := pow_le_pow_right₀ hl₀ (by decide : 1 ≤ 6)
      unfold size
      linarith
    apply le_of_mul_le_mul_left _ hn
    unfold u at lo
    linarith [mul_le_mul_of_nonneg_left ha (mul_pos hn hd).le]
  have hb : scanLevel n ≤ n*d := by
    have ht : 6*scanLevel n*size n 6 ≤ size n D := by
      apply le_trans _ (pow_le_pow_right₀ hl₀ hD)
      have he : 6*scanLevel n ≤ (log n)^2 := by nlinarith [hs.level.2]
      unfold size
      linarith [mul_le_mul_of_nonneg_right he (pow_nonneg H.le 6)]
    apply le_of_mul_le_mul_right _ hk
    linarith
  have hc : 1048576*(scanLevel n)^2*(n*d) ≤ Rate.mass n l r := by
    have ht : 2097152*(scanLevel n)^2 ≤ size n 6 := by
      have he := pow_le_pow_left₀ (by linarith [hs.level.1] : 0 ≤ scanLevel n) hs.level.2 2
      have hf := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1024) hg 4
      unfold size
      linarith [sq_nonneg (log n),mul_le_mul_of_nonneg_right hf (sq_nonneg (log n))]
    linarith [mul_le_mul_of_nonneg_right ht (mul_pos hn hd).le]
  have ha : 1 ≤ 6*n*size n 6/size n D*d := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hq]
    linarith
  have hx : r-l ≤ 3*size n 6*d := by
    apply le_of_mul_le_mul_left _ hn
    unfold u at hi
    linarith
  obtain ⟨z,hu,hv,ha',hb'⟩ := index hl hr hd (by linarith) hx ha ⟨m,hmn⟩ rfl
  exact ⟨z,hu,ha',transfer w hs.level.1 hb hl hr e hw hc hu hv ha' hb'⟩

end Sharp
end OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation.Width.Short
