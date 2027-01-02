module

public import NoUniform.Pieces
import Mathlib.Tactic

/-! # The loss of the new bins in one window

The density has a bump with sign s at x, on an interval [lo,hi] where it is linear otherwise. If the
count errors around x are small, the new bins follow the bump at a cost that is known. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.NoUniform
open SharpCount

variable {n : ℕ} {f : ℝ → ℝ} {X : Fin n → ℝ} {P C : Bins} {p q x l b y c : ℝ}

variable {K lo hi : ℝ} {s : Bool}

/-- The density f has a bump with sign s at x on a linear piece over [lo,hi], and the count errors
of the sample in [lo,hi] around x are small. K is the value of the linear part at x. -/
structure Site (lo hi : ℝ) (f : ℝ → ℝ) (X : Fin n → ℝ) (x l b y K : ℝ) (s : Bool) : Prop where
  cont : Continuous f
  l0 : 0 < l
  b0 : 0 < b
  y32 : 32 ≤ y
  x0 : lo ≤ x
  x1 : x + 5*l ≤ hi
  shape : ∀ t, x - l/4 ≤ t → t ≤ x + 9/4*l → lo ≤ t →
    f t = K + b*(t-x) + (if s then 1 else -1)*(y^3*b*l*bump ((t-x)/l))
  second : ∀ p q, lo ≤ p → p ≤ q → q ≤ hi →
    |prim f q - 2*prim f ((p+q)/2) + prim f p - b*(q-p)^2/4| ≤ 4*y^3*(b*l^2)
  tube : ∀ t, lo ≤ t → t ≤ hi → t ≤ x ∨ x + 2*l ≤ t ∨ s = true →
    |(leftCDF X t - prim f t) - (leftCDF X x - prim f x)| ≤
      b*l^2*((y^3 + 2*y^2*(|t-x|/l))/200)

/-- The case of the whole interval [0,1]. -/
abbrev Window (f : ℝ → ℝ) (X : Fin n → ℝ) (x l b y K : ℝ) (s : Bool) : Prop :=
  Site 0 1 f X x l b y K s

/-- Count errors between two points outside the bump. -/
theorem Site.err (W : Site lo hi f X x l b y K s) {u v r : ℝ} (hu : lo ≤ u)
    (huv : u ≤ v) (hv : v ≤ hi)
    (h1 : u ≤ x ∨ x + 2*l ≤ u ∨ s = true) (h2 : v ≤ x ∨ x + 2*l ≤ v ∨ s = true)
    (r1 : |u-x| ≤ r*l) (r2 : |v-x| ≤ r*l) :
    |massErr f X u v| ≤ b*l^2*((2*y^3 + 4*y^2*r)/200) := by
  have hl := W.l0
  have hb := W.b0
  have e : massErr f X u v = ((leftCDF X v - prim f v) - (leftCDF X x - prim f x)) -
      ((leftCDF X u - prim f u) - (leftCDF X x - prim f x)) := by
    rw [massErr, sampleMass_eq X huv]; ring
  have a1 := W.tube u hu (huv.trans hv) h1
  have a2 := W.tube v (hu.trans huv) hv h2
  have b1 : |u-x|/l ≤ r := (div_le_iff₀ hl).mpr r1
  have b2 : |v-x|/l ≤ r := (div_le_iff₀ hl).mpr r2
  rw [e]
  refine (abs_sub _ _).trans ((add_le_add a2 a1).trans ?_)
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have := mul_le_mul_of_nonneg_left b1 (sq_nonneg y)
  have := mul_le_mul_of_nonneg_left b2 (sq_nonneg y)
  linarith

theorem Site.left (W : Site lo hi f X x l b y K s) {a : ℝ} (h0 : lo ≤ a) (c : ℝ) :
    lossOf f X (leftBins y l x a) ≤
      (∫ t in a..leftEnd l x a, (f t - c)^2) + y^6/40*(b^2*l^3) := by
  have hl := W.l0
  have hb := W.b0
  have hy := W.y32
  have hx := W.x1
  unfold leftEnd leftBins
  split_ifs with h
  · simp only [lossOf, Finset.sum_empty, intervalIntegral.integral_same, zero_add]; positivity
  · push Not at h
    refine piece_loss W.cont hl hb hy (by linarith)
      (W.second _ _ h0 (by linarith) (by linarith)) (fun u v hu huv hv => ?_) c
    have e : ((x - l/8 - a)/l + 9/4)*l = x - l/8 - a + 9/4*l := by field_simp
    refine W.err (h0.trans hu) huv (by linarith) (.inl (by linarith)) (.inl (by linarith)) ?_ ?_
    · rw [e, abs_le]; constructor <;> linarith
    · rw [e, abs_le]; constructor <;> linarith

theorem Site.right (W : Site lo hi f X x l b y K s) {e : ℝ} (h1 : e ≤ hi) (c : ℝ) :
    lossOf f X (rightBins y l x e) ≤
      (∫ t in rightEnd l x e..e, (f t - c)^2) + y^6/40*(b^2*l^3) := by
  have hl := W.l0
  have hb := W.b0
  have hy := W.y32
  have hx := W.x0
  unfold rightEnd rightBins
  split_ifs with h
  · simp only [lossOf, Finset.sum_empty, intervalIntegral.integral_same, zero_add]; positivity
  · push Not at h
    refine piece_loss W.cont hl hb hy (by linarith)
      (W.second _ _ (by linarith) (by linarith) h1) (fun u v hu huv hv => ?_) c
    have e' : ((e - (x + 17/8*l))/l + 9/4)*l = e - (x + 17/8*l) + 9/4*l := by field_simp
    refine W.err (by linarith) huv (by linarith) (.inr (.inl (by linarith)))
      (.inr (.inl (by linarith))) ?_ ?_
    · rw [e', abs_le]; constructor <;> linarith
    · rw [e', abs_le]; constructor <;> linarith

/-- The squared distance to a constant plus the bump, in local units. -/
theorem local_sq {g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (hl : 0 < l)
    {u v : ℝ} (hu : -(1/4) ≤ u) (huv : u ≤ v) (hv : v ≤ 9/4) {c : ℝ}
    (h : ∀ t ∈ Icc (x+u*l) (x+v*l), f t - c = b*(t-x) + y^3*b*l*g ((t-x)/l)) :
    ∫ t in (x+u*l)..(x+v*l), (f t - c)^2 ≤
      (21/20*y^6*(∫ r in u..v, g r^2) + 126*(v-u))*(b^2*l^3) := by
  have h1 := intervalIntegral.integral_mono_on (μ := volume)
    (show x+u*l ≤ x+v*l by linarith [mul_le_mul_of_nonneg_right huv hl.le])
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (u := fun t =>
      (fun r => b^2*l^2*(21/20*y^6*g r^2 + 126)) ((t-x)/l)) (by fun_prop) _ _)
    (f := fun t => (f t - c)^2) fun t ht => by
      simp only [h t ht]
      set r := (t-x)/l with hr
      have e : t - x = r*l := by rw [hr]; field_simp
      have hr1 : u ≤ r := by rw [hr, le_div_iff₀ hl]; linarith [ht.1]
      have hr2 : r ≤ v := by rw [hr, div_le_iff₀ hl]; linarith [ht.2]
      have hr3 : r^2 ≤ 6 := by nlinarith
      have h2 : (r + y^3*g r)^2 ≤ 21/20*y^6*g r^2 + 126 := by
        nlinarith [sq_nonneg (20*r - y^3*g r)]
      rw [e]
      have := mul_le_mul_of_nonneg_left h2 (show 0 ≤ b^2*l^2 by positivity)
      refine le_trans (le_of_eq ?_) this
      ring
  rw [int_scale (fun r => b^2*l^2*(21/20*y^6*g r^2 + 126)) hl] at h1
  refine h1.trans_eq ?_
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
    (Continuous.intervalIntegrable (by fun_prop) _ _) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
  ring

theorem int_bump_out (hp : p ≤ 0) (hq : 2 ≤ q) : ∫ r in p..q, bump r^2 = 12/5 := by
  have hi (r s : ℝ) : IntervalIntegrable (fun r => bump r^2) volume r s :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi p 0) (hi 0 q),
    ← intervalIntegral.integral_add_adjacent_intervals (hi 0 2) (hi 2 q), int_bump_sq]
  have e1 : ∫ r in p..0, bump r^2 = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) fun r hr => by
      rw [uIcc_of_le hp] at hr; simp [bump_of_le hr.2]]
    simp
  have e2 : ∫ r in (2:ℝ)..q, bump r^2 = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) fun r hr => by
      rw [uIcc_of_le hq] at hr; simp [bump_of_ge hr.1]]
    simp
  rw [e1, e2]; ring

/-- **The new bins in the window** follow the bump if its sign is +, and ignore it otherwise. -/
theorem Site.mid (W : Site lo hi f X x l b y K s) {u v : ℝ} (hu0 : lo ≤ u)
    (hu1 : x - l/4 ≤ u) (hu2 : u ≤ x) (hv1 : x + 2*l ≤ v) (hv2 : v ≤ x + 9/4*l) :
    lossOf f X (midBins l x u v s) ≤ (if s then 17/20 else 51/20)*y^6*(b^2*l^3) := by
  have hl := W.l0
  have hb := W.b0
  have hy := W.y32
  have hy0 : 0 < y := by linarith
  have hx1 := W.x1
  have hy6 : 32^6 ≤ y^6 := pow_le_pow_left₀ (by norm_num) hy 6
  have hU : 0 < b^2*l^3 := by positivity
  let p := (u-x)/l
  let q := (v-x)/l
  have ep : x + p*l = u := by simp only [p]; field_simp; ring
  have eq : x + q*l = v := by simp only [q]; field_simp; ring
  have hp1 : -(1/4) ≤ p := by simp only [p]; rw [le_div_iff₀ hl]; linarith
  have hp2 : p ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hl.le
  have hq1 : 2 ≤ q := by simp only [q]; rw [le_div_iff₀ hl]; linarith
  have hq2 : q ≤ 9/4 := by simp only [q]; rw [div_le_iff₀ hl]; linarith
  have hchg {r t : ℝ} (hr : u ≤ r) (hrt : r + l ≤ t) (ht : t ≤ v)
      (h1 : r ≤ x ∨ x + 2*l ≤ r ∨ s = true) (h2 : t ≤ x ∨ x + 2*l ≤ t ∨ s = true) :
      massErr f X r t ^ 2/(t-r) ≤ y^6/6400*(b^2*l^3) := by
    have a := W.err (hu0.trans hr) (show r ≤ t by linarith) (show t ≤ hi by linarith) h1 h2
      (r := 9/4) (by rw [abs_le]; constructor <;> linarith)
      (by rw [abs_le]; constructor <;> linarith)
    have a1 : |massErr f X r t| ≤ b*l^2*(y^3/80) := by
      refine a.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      have := mul_le_mul_of_nonneg_right hy (sq_nonneg y)
      have := pow_pos hy0 3
      linarith
    have a2 : massErr f X r t ^ 2 ≤ (b*l^2*(y^3/80))^2 :=
      sq_le_sq' (abs_le.mp a1).1 (abs_le.mp a1).2
    rw [div_le_iff₀ (by linarith)]
    have a3 := mul_le_mul_of_nonneg_left (show l ≤ t - r by linarith)
      (show 0 ≤ y^6/6400*(b^2*l^3) by positivity)
    refine a2.trans (le_trans (le_of_eq ?_) a3)
    ring
  unfold midBins
  cases hs : s with
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    rw [loss_bin]
    refine (one_bin W.cont X (by linarith) K).trans ?_
    have h1 := hchg le_rfl (show u + l ≤ v by linarith) le_rfl (.inl hu2) (.inr (.inl hv1))
    have h2 := local_sq (x := x) (y := y) (b := b) (g := fun r => -bump r) W.cont (by fun_prop) hl
      hp1 (show p ≤ q by linarith) hq2 (c := K) fun t ht => by
        rw [ep, eq] at ht
        rw [W.shape t (by linarith [ht.1]) (by linarith [ht.2]) (hu0.trans ht.1), hs]
        simp only [Bool.false_eq_true, ite_false]; ring
    rw [ep, eq] at h2
    simp only [neg_sq] at h2
    rw [int_bump_out hp2 hq1] at h2
    have h4 : 21/20*y^6*(12/5) + 126*(q-p) + y^6/6400 ≤ 51/20*y^6 := by linarith
    have := mul_le_mul_of_nonneg_right h4 hU.le
    linarith
  | true =>
    simp only [ite_true]
    have hlx : u < x + l := by linarith
    have hlv : x + l < v := by linarith
    have e0 : lossOf f X {(u,x+l), (x+l,v)} =
        binLossOf f X u (x+l) + binLossOf f X (x+l) v := by
      rw [lossOf, Finset.sum_pair]
      intro h'; have := congrArg Prod.fst h'; simp only at this; linarith
    rw [e0]
    have h1 := hchg le_rfl (show u + l ≤ x + l by linarith) hlv.le (.inl hu2) (.inr (.inr hs))
    have h2 := hchg hlx.le (show x + l + l ≤ v by linarith) le_rfl (.inr (.inr hs))
      (.inr (.inl hv1))
    have h3 := one_bin W.cont X hlx (K + 4/5*(y^3*b*l))
    have h4 := one_bin W.cont X hlv (K - 4/5*(y^3*b*l))
    have h5 := local_sq (x := x) (y := y) (b := b) (g := fun r => bump r - 4/5) W.cont
      (by fun_prop) hl hp1 (show p ≤ 1 by linarith) (by norm_num)
      (c := K + 4/5*(y^3*b*l)) fun t ht => by
        rw [ep, one_mul] at ht
        rw [W.shape t (by linarith [ht.1]) (by linarith [ht.2]) (hu0.trans ht.1), hs]
        simp only [ite_true]; ring
    have h6 := local_sq (x := x) (y := y) (b := b) (g := fun r => bump r + 4/5) W.cont
      (by fun_prop) hl (by norm_num) (show 1 ≤ q by linarith) hq2
      (c := K - 4/5*(y^3*b*l)) fun t ht => by
        rw [eq, one_mul] at ht
        rw [W.shape t (by linarith [ht.1]) (by linarith [ht.2]) (by linarith [ht.1]), hs]
        simp only [ite_true]; ring
    rw [ep, one_mul] at h5
    rw [eq, one_mul] at h6
    have h7 := int_left hp1 hp2
    have h8 := int_right hq1 hq2
    have h9 : (21/20*y^6*(∫ r in p..1, (bump r - 4/5)^2) + 126*(1-p)) +
        (21/20*y^6*(∫ r in (1:ℝ)..q, (bump r + 4/5)^2) + 126*(q-1)) + y^6/6400 + y^6/6400 ≤
        17/20*y^6 := by
      have := mul_le_mul_of_nonneg_left h7 (show 0 ≤ 21/20*y^6 by positivity)
      have := mul_le_mul_of_nonneg_left h8 (show 0 ≤ 21/20*y^6 by positivity)
      linarith
    have := mul_le_mul_of_nonneg_right h9 hU.le
    linarith

/-- **The new bins between two knots.** The old histogram is any function that is constant on the
left and on the right of the bump. -/
theorem Site.new (W : Site lo hi f X x l b y K s) {a e : ℝ} (ha : lo ≤ a)
    (hax : a ≤ x) (he : x + 2*l ≤ e) (he1 : e ≤ hi) {H : ℝ → ℝ} {c₁ c₂ : ℝ}
    (h1 : ∀ t ∈ Ico a x, H t = c₁)
    (h2 : ∀ t ∈ Ico (x+2*l) e, H t = c₂)
    (hi : IntervalIntegrable (fun t => (H t - f t)^2) volume a e)
    (hbad : (if s then 3/2 else 3)*y^6*(b^2*l^3) ≤ ∫ t in x..(x+2*l), (H t - f t)^2) :
    lossOf f X (newBins y l x a e s) ≤ (∫ t in a..e, (H t - f t)^2) - y^6/5*(b^2*l^3) := by
  have hl := W.l0
  have hU : 0 < b^2*l^3 := by have := W.b0; positivity
  have hy : 0 < y := by linarith [W.y32]
  obtain ⟨a1, a2, a3, a4⟩ := left_patch (y := y) hl hax
  obtain ⟨b1, b2, b3, b4⟩ := right_patch (y := y) hl he
  have m2 := W.mid (ha.trans a3) a1 a2 b1 b2
  have f1 := W.left ha c₁
  have f2 := W.right he1 c₂
  have m1 := mid_patch hl a2 b1 s
  set u := leftEnd l x a
  set v := rightEnd l x e
  have huv : u ≤ v := by linarith
  rw [newBins, (a4.append m1 a3 huv).lossOf_append b4, a4.lossOf_append m1]
  have hsub {r t : ℝ} (hr : a ≤ r) (hrt : r ≤ t) (ht : t ≤ e) :
      IntervalIntegrable (fun t => (H t - f t)^2) volume r t := hi.mono_set (by
    rw [uIcc_of_le hrt, uIcc_of_le (hr.trans (hrt.trans ht))]; exact Icc_subset_Icc hr ht)
  have heq {r t c : ℝ} (hrt : r ≤ t) (h : ∀ z ∈ Ico r t, H z = c) :
      ∫ z in r..t, (f z - c)^2 = ∫ z in r..t, (H z - f z)^2 := by
    rw [intervalIntegral.integral_of_le hrt, intervalIntegral.integral_of_le hrt,
      ← integral_Ico_eq_integral_Ioc, ← integral_Ico_eq_integral_Ioc]
    refine setIntegral_congr_fun measurableSet_Ico fun z hz => ?_
    simp only [h z hz]; ring
  rw [heq a3 fun z hz => h1 z ⟨hz.1, hz.2.trans_le a2⟩] at f1
  rw [heq b3 fun z hz => h2 z ⟨b1.trans hz.1, hz.2⟩] at f2
  have g1 := intervalIntegral.integral_add_adjacent_intervals (hsub le_rfl a3 (huv.trans b3))
    (hsub a3 huv b3)
  have g2 := intervalIntegral.integral_add_adjacent_intervals
    (hsub le_rfl (a3.trans huv) b3) (hsub (a3.trans huv) b3 le_rfl)
  have g3 := intervalIntegral.integral_mono_interval a2 (show x ≤ x + 2*l by linarith) b1
    (Eventually.of_forall fun t => sq_nonneg (H t - f t)) (hsub a3 huv b3)
  have g4 : (if s then 17/20 else 51/20)*y^6*(b^2*l^3) + y^6/4*(b^2*l^3) ≤
      (if s then 3/2 else 3)*y^6*(b^2*l^3) := by
    have : 0 < y^6*(b^2*l^3) := by positivity
    cases s <;> simp <;> linarith
  linarith

end OracleCount.NoUniform
